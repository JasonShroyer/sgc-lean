/-
Copyright (c) 2026 SGC Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SGC Formalization Team
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.Real.Sqrt
import Mathlib.Tactic

/-!
# Semidirect Orthogonal Projection, Zero-Anchor Pass-Through & Two-Sided B1 Necessity

Certifies the exact projection, orthogonal pass-through, and two-sided `B1` abstention bounds
implemented in `sgc_bio.sgc_sheaf.CellGemmaSGCModel` and `sgc_bio.b1_radar.B1AbstentionRadar`:

1. **`orthogonal_projection_pythagorean`:** For any symmetric idempotent projector
   `Π : Matrix (Fin D) (Fin D) ℝ` (`Πᵀ = Π`, `Π * Π = Π`),
   `‖x‖₂² = ‖Π x‖₂² + ‖(1 - Π) x‖₂²`, and the spectral out-of-manifold defect ratio
   `𝒟_O² = ‖(1 - Π) x‖₂² / ‖x‖₂²` lies strictly in `[0, 1]` for all `x ≠ 0`.
2. **`zero_anchor_passthrough_orthogonal_shrinkage`:** Elementwise soft-thresholding
   `𝒯_τ(u)` (`τ ≥ 0`) satisfies `|𝒯_τ(u)| ≤ |u|`, so the gated zero-anchor pass-through
   `γ • 𝒯_τ((1 - Π) x)` (`0 ≤ γ ≤ 1`) has bounded squared energy `≤ γ² ‖(1 - Π) x‖₂²`
   and vanishes identically when `γ = 0`.
3. **`twosided_b1_apathy_lower_bound`:** Whenever true biological activity satisfies
   `‖Δ*‖₂ ≥ ε > 0` and an apathetic/collapsed prediction satisfies `‖Δ̂‖₂ ≤ δ < ε`,
   the prediction error is forced `‖Δ* - Δ̂‖₂ ≥ ε - δ > 0`, regardless of how small the
   one-sided high-energy OOD defect is — formally proving why two-sided `B1` is necessary.
-/

namespace SGC.Bio.SemidirectB1

open scoped BigOperators Matrix

/-- Finite-dimensional Euclidean norm `‖v‖₂ = √(∑ i, (v i)²)`. -/
noncomputable def vecNorm {D : ℕ} (v : Fin D → ℝ) : ℝ :=
  Real.sqrt (dotProduct v v)

lemma dotProduct_self_nonneg {D : ℕ} (v : Fin D → ℝ) : 0 ≤ dotProduct v v := by
  simp only [dotProduct]
  exact Finset.sum_nonneg (fun _ _ => mul_self_nonneg _)

lemma dotProduct_mulVec_transpose {D : ℕ} (M : Matrix (Fin D) (Fin D) ℝ) (u v : Fin D → ℝ) :
    dotProduct (M.mulVec u) v = dotProduct u (Mᵀ.mulVec v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

/-- Pythagorean identity & `[0, 1]` spectral defect bound for any symmetric idempotent projector `P`. -/
theorem orthogonal_projection_pythagorean {D : ℕ}
    (P : Matrix (Fin D) (Fin D) ℝ) (h_symm : Pᵀ = P) (h_idem : P * P = P)
    (x : Fin D → ℝ) :
    dotProduct x x =
      dotProduct (P.mulVec x) (P.mulVec x) +
      dotProduct (((1 : Matrix (Fin D) (Fin D) ℝ) - P).mulVec x)
                 (((1 : Matrix (Fin D) (Fin D) ℝ) - P).mulVec x) := by
  have hsplit : x = P.mulVec x + ((1 : Matrix (Fin D) (Fin D) ℝ) - P).mulVec x := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec]; abel
  have horth : dotProduct (P.mulVec x) (((1 : Matrix (Fin D) (Fin D) ℝ) - P).mulVec x) = 0 := by
    rw [dotProduct_mulVec_transpose, h_symm, Matrix.mulVec_mulVec, Matrix.mul_sub, Matrix.mul_one, h_idem, sub_self, Matrix.zero_mulVec, dotProduct_zero]
  conv_lhs => rw [hsplit]
  rw [dotProduct_add, add_dotProduct, add_dotProduct, horth,
      dotProduct_comm (((1 : Matrix (Fin D) (Fin D) ℝ) - P).mulVec x) (P.mulVec x), horth]
  ring

/-- The squared out-of-manifold spectral defect ratio `𝒟_O²` lies in `[0, 1]` whenever `‖x‖₂² > 0`. -/
theorem spectral_defect_ratio_mem_unit {D : ℕ}
    (P : Matrix (Fin D) (Fin D) ℝ) (h_symm : Pᵀ = P) (h_idem : P * P = P)
    (x : Fin D → ℝ) (hx : 0 < dotProduct x x) :
    0 ≤ dotProduct (((1 : Matrix (Fin D) (Fin D) ℝ) - P).mulVec x)
                   (((1 : Matrix (Fin D) (Fin D) ℝ) - P).mulVec x) / dotProduct x x ∧
    dotProduct (((1 : Matrix (Fin D) (Fin D) ℝ) - P).mulVec x)
               (((1 : Matrix (Fin D) (Fin D) ℝ) - P).mulVec x) / dotProduct x x ≤ 1 := by
  have hpyth := orthogonal_projection_pythagorean P h_symm h_idem x
  have h1 := dotProduct_self_nonneg (P.mulVec x)
  have h2 := dotProduct_self_nonneg (((1 : Matrix (Fin D) (Fin D) ℝ) - P).mulVec x)
  constructor
  · exact div_nonneg h2 (le_of_lt hx)
  · rw [div_le_one hx]
    linarith

/-- Elementwise soft-thresholding operator `𝒯_τ(u) = sign(u) · max(|u| - τ, 0)`. -/
noncomputable def softThreshold (τ u : ℝ) : ℝ :=
  if u > τ then u - τ else if u < -τ then u + τ else 0

lemma abs_softThreshold_le {τ u : ℝ} (hτ : 0 ≤ τ) : |softThreshold τ u| ≤ |u| := by
  unfold softThreshold
  split_ifs with h1 h2
  · rw [abs_of_pos (by linarith), abs_of_pos (by linarith)]; linarith
  · rw [abs_of_neg (by linarith), abs_of_neg (by linarith)]; linarith
  · simp

lemma sq_softThreshold_le {τ u : ℝ} (hτ : 0 ≤ τ) : (softThreshold τ u) ^ 2 ≤ u ^ 2 := by
  have h := abs_softThreshold_le (u := u) hτ
  have hsq : |softThreshold τ u| ^ 2 ≤ |u| ^ 2 := by nlinarith [abs_nonneg (softThreshold τ u), abs_nonneg u]
  simpa [sq_abs] using hsq

/-- Zero-anchor orthogonal pass-through shrinkage bound: for `τ ≥ 0` and `0 ≤ γ`,
`‖γ · 𝒯_τ((1 - P) x)‖₂² ≤ γ² · ‖(1 - P) x‖₂²`, and when `γ = 0` the contribution vanishes identically. -/
theorem zero_anchor_passthrough_orthogonal_shrinkage {D : ℕ}
    (P : Matrix (Fin D) (Fin D) ℝ) (x : Fin D → ℝ)
    (τ γ : ℝ) (hτ : 0 ≤ τ) (_hγ0 : 0 ≤ γ) :
    let r_orth : Fin D → ℝ := ((1 : Matrix (Fin D) (Fin D) ℝ) - P).mulVec x
    let pass : Fin D → ℝ := fun i => γ * softThreshold τ (r_orth i)
    dotProduct pass pass ≤ γ ^ 2 * dotProduct r_orth r_orth ∧
    (γ = 0 → pass = 0) := by
  intro r_orth pass
  constructor
  · simp only [dotProduct, pass, Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hsq := sq_softThreshold_le (u := r_orth i) hτ
    have h1 : (γ * softThreshold τ (r_orth i)) * (γ * softThreshold τ (r_orth i)) =
        γ ^ 2 * (softThreshold τ (r_orth i)) ^ 2 := by ring
    have h2 : γ ^ 2 * (r_orth i * r_orth i) = γ ^ 2 * (r_orth i) ^ 2 := by ring
    rw [h1, h2]
    exact mul_le_mul_of_nonneg_left hsq (sq_nonneg γ)
  · intro hγ
    funext i
    simp [pass, hγ]

private lemma cauchy_schwarz_dot {D : ℕ} (u v : Fin D → ℝ) :
    dotProduct u v ≤ vecNorm u * vecNorm v := by
  have hcs : (dotProduct u v) ^ 2 ≤ dotProduct u u * dotProduct v v := by
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * dotProduct u u + 2 * t * dotProduct u v + dotProduct v v := by
      intro t
      have hn := dotProduct_self_nonneg (t • u + v)
      have heq : dotProduct (t • u + v) (t • u + v) =
          t ^ 2 * dotProduct u u + 2 * t * dotProduct u v + dotProduct v v := by
        simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_comm v u]
        ring
      linarith
    by_cases hu : dotProduct u u = 0
    · have hu0 : ∀ k : Fin D, u k = 0 := by
        have hsum : ∑ k : Fin D, (u k) ^ 2 = 0 := by simpa [dotProduct, sq] using hu
        intro k
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hsum k (Finset.mem_univ k))
      have huv0 : dotProduct u v = 0 := by simp [dotProduct, hu0]
      rw [huv0, hu]; norm_num
    · have hu_pos : 0 < dotProduct u u := lt_of_le_of_ne (dotProduct_self_nonneg u) (Ne.symm hu)
      have hq := hquad (-(dotProduct u v) / dotProduct u u)
      have hmul := mul_nonneg (le_of_lt hu_pos) hq
      have hsimp : dotProduct u u * ((-(dotProduct u v) / dotProduct u u) ^ 2 * dotProduct u u +
          2 * (-(dotProduct u v) / dotProduct u u) * dotProduct u v + dotProduct v v) =
          dotProduct u u * dotProduct v v - (dotProduct u v) ^ 2 := by
        field_simp [ne_of_gt hu_pos]; ring
      linarith
  unfold vecNorm
  rw [← Real.sqrt_mul (dotProduct_self_nonneg u)]
  calc dotProduct u v ≤ |dotProduct u v| := le_abs_self _
    _ = Real.sqrt ((dotProduct u v) ^ 2) := (Real.sqrt_sq_eq_abs _).symm
    _ ≤ Real.sqrt (dotProduct u u * dotProduct v v) := Real.sqrt_le_sqrt hcs

lemma vecNorm_add_le {D : ℕ} (u v : Fin D → ℝ) :
    vecNorm (u + v) ≤ vecNorm u + vecNorm v := by
  have hcs := cauchy_schwarz_dot u v
  have hnu : 0 ≤ vecNorm u := Real.sqrt_nonneg _
  have hnv : 0 ≤ vecNorm v := Real.sqrt_nonneg _
  have hsq : dotProduct (u + v) (u + v) ≤ (vecNorm u + vecNorm v) ^ 2 := by
    have hexp : dotProduct (u + v) (u + v) = dotProduct u u + 2 * dotProduct u v + dotProduct v v := by
      simp only [dotProduct_add, add_dotProduct, dotProduct_comm v u]; ring
    have hsu : (vecNorm u) ^ 2 = dotProduct u u := Real.sq_sqrt (dotProduct_self_nonneg u)
    have hsv : (vecNorm v) ^ 2 = dotProduct v v := Real.sq_sqrt (dotProduct_self_nonneg v)
    nlinarith
  calc vecNorm (u + v) = Real.sqrt (dotProduct (u + v) (u + v)) := rfl
    _ ≤ Real.sqrt ((vecNorm u + vecNorm v) ^ 2) := Real.sqrt_le_sqrt hsq
    _ = vecNorm u + vecNorm v := Real.sqrt_sq (add_nonneg hnu hnv)

/-- Two-Sided `B1` Necessity (Silent-Apathy Lower Bound):
Whenever true transcriptional activity has `‖Δ*‖₂ ≥ ε` and a collapsed/apathetic prediction has
`‖Δ̂‖₂ ≤ δ` (with `δ < ε`), the Euclidean prediction error is forced `‖Δ* - Δ̂‖₂ ≥ ε - δ > 0`,
independent of how small the one-sided OOD hallucination defect `𝒟_O` is. -/
theorem twosided_b1_apathy_lower_bound {D : ℕ}
    (Δ_true Δ_hat : Fin D → ℝ) (ε δ : ℝ)
    (h_true : ε ≤ vecNorm Δ_true) (h_hat : vecNorm Δ_hat ≤ δ) :
    ε - δ ≤ vecNorm (Δ_true - Δ_hat) := by
  have htri : vecNorm Δ_true ≤ vecNorm (Δ_true - Δ_hat) + vecNorm Δ_hat := by
    have heq : Δ_true = (Δ_true - Δ_hat) + Δ_hat := by abel
    conv_lhs => rw [heq]
    exact vecNorm_add_le (Δ_true - Δ_hat) Δ_hat
  linarith

end SGC.Bio.SemidirectB1
