/-
Copyright (c) 2026 SGC Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SGC Formalization Team
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Matrix.Invertible
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Data.Real.Basic
import Mathlib.Tactic

/-!
# Cayley Orthogonal Cellular Sheaf Transport, Gauge Invariance & Energy Descent

Certifies the exact finite-dimensional sheaf mathematics implemented in
`sgc_bio.sgc_sheaf.OrthogonalSheafLayer`:

1. **`cayley_one_add_isUnit` & `cayley_orthogonal`:** For any skew-symmetric matrix
   `A : Matrix (Fin K) (Fin K) ℝ` (`Aᵀ = -A`), `1 + A` is invertible, and the Cayley
   transform `P(A) = (1 - A) * (1 + A)⁻¹` is strictly orthogonal (`Pᵀ * P = 1` and `P * Pᵀ = 1`).
2. **`cayley_preserves_norm`:** `‖P(A) v‖₂² = ‖v‖₂²` for every fiber vector `v`.
3. **`sheaf_coboundary_nonneg`**, **`sheaf_coboundary_zero_iff_flat`**, and
   **`sheaf_coboundary_gauge_invariant`:** The weighted sheaf coboundary energy is non-negative,
   vanishes iff `S` is a global flat section on active edges, and is strictly invariant under
   local `O(K)` stalk gauge transformations `S_i ↦ Q_i S_i`, `P_{j→i} ↦ Q_i P_{j→i} Q_jᵀ`.
4. **`sheaf_laplacian_energy_descent`:** For any symmetric Laplacian `L` satisfying the
   operator bound `⟨L v, L v⟩ ≤ Λ ⟨v, L v⟩` (`0 < Λ`), one diffusion step `S' = S - η L S`
   strictly satisfies `E(S') ≤ E(S)` for all `0 ≤ η ≤ 2 / Λ`.
-/

namespace SGC.Bio.CayleySheaf

open scoped BigOperators Matrix

lemma dotProduct_mulVec_transpose {K : ℕ} (M : Matrix (Fin K) (Fin K) ℝ) (u v : Fin K → ℝ) :
    dotProduct (M.mulVec u) v = dotProduct u (Mᵀ.mulVec v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  apply Finset.sum_congr rfl; intro i _
  apply Finset.sum_congr rfl; intro j _
  ring

/-- Skew-symmetric quadratic forms vanish identically: `Aᵀ = -A → ⟨v, A v⟩ = 0`. -/
lemma skew_quad_zero {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) (hA : Aᵀ = -A) (v : Fin K → ℝ) :
    dotProduct v (A.mulVec v) = 0 := by
  have h1 : dotProduct v (A.mulVec v) = dotProduct v (Aᵀ.mulVec v) := by
    rw [dotProduct_comm, dotProduct_mulVec_transpose]
  rw [hA, Matrix.neg_mulVec, dotProduct_neg] at h1
  linarith

/-- For skew-symmetric `A`, `⟨v, (1 + A) v⟩ = ‖v‖₂²`. -/
theorem cayley_one_add_quad {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) (hA : Aᵀ = -A) (v : Fin K → ℝ) :
    dotProduct v (((1 : Matrix (Fin K) (Fin K) ℝ) + A).mulVec v) = dotProduct v v := by
  rw [Matrix.add_mulVec, Matrix.one_mulVec, dotProduct_add, skew_quad_zero A hA v, add_zero]

/-- For skew-symmetric `A`, `1 + A` is invertible (`IsUnit (1 + A)`). -/
theorem cayley_one_add_isUnit {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) (hA : Aᵀ = -A) :
    IsUnit ((1 : Matrix (Fin K) (Fin K) ℝ) + A) := by
  have hinj : Function.Injective ((1 + A).mulVec) := by
    intro u v huv
    have h0 : (1 + A).mulVec (u - v) = 0 := by rw [Matrix.mulVec_sub, huv, sub_self]
    have hq : dotProduct (u - v) (u - v) = 0 := by
      rw [← cayley_one_add_quad A hA (u - v), h0, dotProduct_zero]
    have hsum : ∑ k : Fin K, (u k - v k) ^ 2 = 0 := by
      simpa [dotProduct, sq] using hq
    have hzero : ∀ k : Fin K, (u k - v k) ^ 2 = 0 := fun k =>
      (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg (u i - v i))).mp hsum k (Finset.mem_univ k)
    funext k
    have hk : u k - v k = 0 := sq_eq_zero_iff.mp (hzero k)
    linarith
  have hlin : Function.Injective (Matrix.toLin' (1 + A)) := hinj
  have hbi := LinearMap.injective_iff_surjective.mp hlin
  let e := LinearEquiv.ofBijective (Matrix.toLin' (1 + A)) ⟨hlin, hbi⟩
  let B : Matrix (Fin K) (Fin K) ℝ := LinearMap.toMatrix' e.symm.toLinearMap
  have hmul_r : (1 + A) * B = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    exact LinearMap.ext fun v => e.apply_symm_apply v
  have hmul_l : B * (1 + A) = 1 := by
    apply Matrix.toLin'.injective
    rw [Matrix.toLin'_mul, Matrix.toLin'_one, Matrix.toLin'_toMatrix']
    exact LinearMap.ext fun v => e.symm_apply_apply v
  exact isUnit_iff_exists.mpr ⟨B, hmul_r, hmul_l⟩

/-- For skew-symmetric `A`, `1 - A` is also invertible (`IsUnit (1 - A)`). -/
lemma cayley_one_sub_isUnit {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) (hA : Aᵀ = -A) :
    IsUnit ((1 : Matrix (Fin K) (Fin K) ℝ) - A) := by
  have hneg : (-A)ᵀ = -(-A) := by simp [Matrix.transpose_neg, hA]
  simpa [sub_eq_add_neg] using cayley_one_add_isUnit (-A) hneg

/-- Cayley orthogonal transform `P(A) = (1 - A) * (1 + A)⁻¹`. -/
noncomputable def cayleyTransform {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) : Matrix (Fin K) (Fin K) ℝ :=
  (1 - A) * (1 + A)⁻¹

/-- Cayley transform of any skew-symmetric matrix is strictly orthogonal: `Pᵀ P = 1` and `P Pᵀ = 1`. -/
theorem cayley_orthogonal {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) (hA : Aᵀ = -A) :
    (cayleyTransform A)ᵀ * cayleyTransform A = 1 ∧
    cayleyTransform A * (cayleyTransform A)ᵀ = 1 := by
  have hu_add : IsUnit ((1 : Matrix (Fin K) (Fin K) ℝ) + A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (cayley_one_add_isUnit A hA)
  have hu_sub : IsUnit ((1 : Matrix (Fin K) (Fin K) ℝ) - A).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (cayley_one_sub_isUnit A hA)
  have hmul_inv_add : (1 + A) * (1 + A)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu_add
  have hinv_mul_add : (1 + A)⁻¹ * (1 + A) = 1 := Matrix.nonsing_inv_mul _ hu_add
  have hmul_inv_sub : (1 - A) * (1 - A)⁻¹ = 1 := Matrix.mul_nonsing_inv _ hu_sub
  have hinv_mul_sub : (1 - A)⁻¹ * (1 - A) = 1 := Matrix.nonsing_inv_mul _ hu_sub
  have hcomm : (1 - A) * (1 + A) = (1 + A) * (1 - A) := by noncomm_ring
  have hT_add : ((1 : Matrix (Fin K) (Fin K) ℝ) + A)ᵀ = 1 - A := by
    simp [Matrix.transpose_add, hA, sub_eq_add_neg]
  have hT_sub : ((1 : Matrix (Fin K) (Fin K) ℝ) - A)ᵀ = 1 + A := by
    simp [Matrix.transpose_sub, hA]
  have hT_inv_add : ((1 + A)⁻¹)ᵀ = (1 - A)⁻¹ := by
    have h1 : (1 - A) * ((1 + A)⁻¹)ᵀ = 1 := by
      rw [← hT_add, ← Matrix.transpose_mul, hinv_mul_add, Matrix.transpose_one]
    calc ((1 + A)⁻¹)ᵀ = 1 * ((1 + A)⁻¹)ᵀ := by simp
      _ = ((1 - A)⁻¹ * (1 - A)) * ((1 + A)⁻¹)ᵀ := by rw [hinv_mul_sub]
      _ = (1 - A)⁻¹ * ((1 - A) * ((1 + A)⁻¹)ᵀ) := by rw [Matrix.mul_assoc]
      _ = (1 - A)⁻¹ := by rw [h1, Matrix.mul_one]
  have hPT : (cayleyTransform A)ᵀ = (1 - A)⁻¹ * (1 + A) := by
    unfold cayleyTransform
    rw [Matrix.transpose_mul, hT_inv_add, hT_sub]
  have hleft : (cayleyTransform A)ᵀ * cayleyTransform A = 1 := by
    rw [hPT, cayleyTransform]
    calc (1 - A)⁻¹ * (1 + A) * ((1 - A) * (1 + A)⁻¹)
        = (1 - A)⁻¹ * ((1 + A) * (1 - A)) * (1 + A)⁻¹ := by simp [Matrix.mul_assoc]
      _ = (1 - A)⁻¹ * ((1 - A) * (1 + A)) * (1 + A)⁻¹ := by rw [hcomm]
      _ = ((1 - A)⁻¹ * (1 - A)) * ((1 + A) * (1 + A)⁻¹) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hinv_mul_sub, hmul_inv_add, Matrix.mul_one]
  have hcomm_inv : (1 + A)⁻¹ * (1 - A)⁻¹ = (1 - A)⁻¹ * (1 + A)⁻¹ := by
    have hprod : ((1 - A) * (1 + A)) * ((1 + A)⁻¹ * (1 - A)⁻¹) = 1 := by
      calc (1 - A) * (1 + A) * ((1 + A)⁻¹ * (1 - A)⁻¹)
          = (1 - A) * ((1 + A) * (1 + A)⁻¹) * (1 - A)⁻¹ := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hmul_inv_add, Matrix.mul_one, hmul_inv_sub]
    have hprod2 : ((1 + A) * (1 - A)) * ((1 - A)⁻¹ * (1 + A)⁻¹) = 1 := by
      calc (1 + A) * (1 - A) * ((1 - A)⁻¹ * (1 + A)⁻¹)
          = (1 + A) * ((1 - A) * (1 - A)⁻¹) * (1 + A)⁻¹ := by simp [Matrix.mul_assoc]
        _ = 1 := by rw [hmul_inv_sub, Matrix.mul_one, hmul_inv_add]
    have hdet : IsUnit ((1 - A) * (1 + A)).det := by
      rw [Matrix.det_mul]; exact hu_sub.mul hu_add
    have hl : ((1 - A) * (1 + A))⁻¹ * ((1 - A) * (1 + A)) = 1 := Matrix.nonsing_inv_mul _ hdet
    calc (1 + A)⁻¹ * (1 - A)⁻¹
        = 1 * ((1 + A)⁻¹ * (1 - A)⁻¹) := by simp
      _ = (((1 - A) * (1 + A))⁻¹ * ((1 - A) * (1 + A))) * ((1 + A)⁻¹ * (1 - A)⁻¹) := by rw [hl]
      _ = ((1 - A) * (1 + A))⁻¹ * (((1 - A) * (1 + A)) * ((1 + A)⁻¹ * (1 - A)⁻¹)) := by simp [Matrix.mul_assoc]
      _ = ((1 - A) * (1 + A))⁻¹ := by rw [hprod, Matrix.mul_one]
      _ = ((1 - A) * (1 + A))⁻¹ * (((1 + A) * (1 - A)) * ((1 - A)⁻¹ * (1 + A)⁻¹)) := by rw [hprod2, Matrix.mul_one]
      _ = (((1 - A) * (1 + A))⁻¹ * ((1 - A) * (1 + A))) * ((1 - A)⁻¹ * (1 + A)⁻¹) := by rw [← hcomm]; simp [Matrix.mul_assoc]
      _ = (1 - A)⁻¹ * (1 + A)⁻¹ := by rw [hl, Matrix.one_mul]
  have hright : cayleyTransform A * (cayleyTransform A)ᵀ = 1 := by
    rw [hPT, cayleyTransform]
    calc (1 - A) * (1 + A)⁻¹ * ((1 - A)⁻¹ * (1 + A))
        = (1 - A) * ((1 + A)⁻¹ * (1 - A)⁻¹) * (1 + A) := by simp [Matrix.mul_assoc]
      _ = (1 - A) * ((1 - A)⁻¹ * (1 + A)⁻¹) * (1 + A) := by rw [hcomm_inv]
      _ = ((1 - A) * (1 - A)⁻¹) * ((1 + A)⁻¹ * (1 + A)) := by simp [Matrix.mul_assoc]
      _ = 1 := by rw [hmul_inv_sub, hinv_mul_add, Matrix.mul_one]
  exact ⟨hleft, hright⟩

/-- Any orthogonal matrix `Q` (`Qᵀ Q = 1`) preserves squared Euclidean fiber norms. -/
lemma orth_preserves_norm {K : ℕ} (Q : Matrix (Fin K) (Fin K) ℝ) (hQ : Qᵀ * Q = 1) (v : Fin K → ℝ) :
    dotProduct (Q.mulVec v) (Q.mulVec v) = dotProduct v v := by
  rw [dotProduct_mulVec_transpose, Matrix.mulVec_mulVec, hQ, Matrix.one_mulVec]

/-- Cayley parallel transport preserves fiber norm: `‖P(A) v‖₂² = ‖v‖₂²`. -/
theorem cayley_preserves_norm {K : ℕ} (A : Matrix (Fin K) (Fin K) ℝ) (hA : Aᵀ = -A) (v : Fin K → ℝ) :
    dotProduct ((cayleyTransform A).mulVec v) ((cayleyTransform A).mulVec v) = dotProduct v v :=
  orth_preserves_norm (cayleyTransform A) (cayley_orthogonal A hA).1 v

/-- Weighted cellular sheaf coboundary energy `E_sheaf(S, P) = ∑_e w_e ‖S_{dst e} - P_e S_{src e}‖₂²`. -/
def sheafCoboundaryEnergy {V E K : ℕ}
    (src dst : Fin E → Fin V) (w : Fin E → ℝ)
    (P : Fin E → Matrix (Fin K) (Fin K) ℝ)
    (S : Fin V → Fin K → ℝ) : ℝ :=
  ∑ e : Fin E,
    w e * dotProduct (S (dst e) - (P e).mulVec (S (src e)))
                     (S (dst e) - (P e).mulVec (S (src e)))

/-- Sheaf coboundary energy is always non-negative when edge weights `w e ≥ 0`. -/
theorem sheaf_coboundary_nonneg {V E K : ℕ}
    (src dst : Fin E → Fin V) (w : Fin E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (P : Fin E → Matrix (Fin K) (Fin K) ℝ) (S : Fin V → Fin K → ℝ) :
    0 ≤ sheafCoboundaryEnergy src dst w P S := by
  unfold sheafCoboundaryEnergy
  apply Finset.sum_nonneg
  intro e _
  have hd : 0 ≤ dotProduct (S (dst e) - (P e).mulVec (S (src e)))
                           (S (dst e) - (P e).mulVec (S (src e))) := by
    simp only [dotProduct]
    exact Finset.sum_nonneg (fun k _ => mul_self_nonneg _)
  exact mul_nonneg (hw e) hd

/-- Sheaf coboundary energy vanishes iff `S` is a global flat section on all positive-weight edges. -/
theorem sheaf_coboundary_zero_iff_flat {V E K : ℕ}
    (src dst : Fin E → Fin V) (w : Fin E → ℝ) (hw : ∀ e, 0 ≤ w e)
    (P : Fin E → Matrix (Fin K) (Fin K) ℝ) (S : Fin V → Fin K → ℝ) :
    sheafCoboundaryEnergy src dst w P S = 0 ↔
    ∀ e : Fin E, 0 < w e → S (dst e) = (P e).mulVec (S (src e)) := by
  unfold sheafCoboundaryEnergy
  rw [Finset.sum_eq_zero_iff_of_nonneg]
  · constructor
    · intro h e hwe
      have he := h e (Finset.mem_univ e)
      rcases mul_eq_zero.mp he with hw0 | hd0
      · linarith
      · have hsq : ∀ k : Fin K, (S (dst e) k - (P e).mulVec (S (src e)) k) ^ 2 = 0 := by
          have hsum : ∑ k : Fin K, (S (dst e) k - (P e).mulVec (S (src e)) k) ^ 2 = 0 := by
            simpa [dotProduct, sq] using hd0
          exact fun k => (Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hsum k (Finset.mem_univ k)
        funext k
        linarith [sq_eq_zero_iff.mp (hsq k)]
    · intro hflat e _
      by_cases hwe : 0 < w e
      · rw [hflat e hwe, sub_self, dotProduct_zero, mul_zero]
      · have hw0 : w e = 0 := le_antisymm (not_lt.mp hwe) (hw e)
        rw [hw0, zero_mul]
  · intro e _
    exact mul_nonneg (hw e) (by simp only [dotProduct]; exact Finset.sum_nonneg (fun k _ => mul_self_nonneg _))

/-- Local `O(K)` stalk gauge invariance: rotating `S_i ↦ Q_i S_i` and transporting
`P_{j→i} ↦ Q_i P_{j→i} Q_jᵀ` leaves `sheafCoboundaryEnergy` identically unchanged. -/
theorem sheaf_coboundary_gauge_invariant {V E K : ℕ}
    (src dst : Fin E → Fin V) (w : Fin E → ℝ)
    (P : Fin E → Matrix (Fin K) (Fin K) ℝ) (S : Fin V → Fin K → ℝ)
    (Q : Fin V → Matrix (Fin K) (Fin K) ℝ)
    (hQ : ∀ v, (Q v)ᵀ * Q v = 1) :
    sheafCoboundaryEnergy src dst w
      (fun e => Q (dst e) * P e * (Q (src e))ᵀ)
      (fun v => (Q v).mulVec (S v)) =
    sheafCoboundaryEnergy src dst w P S := by
  unfold sheafCoboundaryEnergy
  apply Finset.sum_congr rfl
  intro e _
  congr 1
  have hfact :
      (Q (dst e)).mulVec (S (dst e)) -
        (Q (dst e) * P e * (Q (src e))ᵀ).mulVec ((Q (src e)).mulVec (S (src e))) =
      (Q (dst e)).mulVec (S (dst e) - (P e).mulVec (S (src e))) := by
    rw [Matrix.mulVec_mulVec, Matrix.mul_assoc (Q (dst e) * P e), hQ (src e), Matrix.mul_one]
    rw [← Matrix.mulVec_mulVec, ← Matrix.mulVec_sub]
  rw [hfact]
  exact orth_preserves_norm (Q (dst e)) (hQ (dst e)) _

/-- Monotone energy descent for bounded-step sheaf Laplacian diffusion `S' = S - η L S`:
for any symmetric `L` (`Lᵀ = L`) satisfying `⟨L v, L v⟩ ≤ Λ ⟨v, L v⟩` (`0 < Λ`) and
`0 ≤ η ≤ 2 / Λ`, one diffusion step satisfies `⟨S', L S'⟩ ≤ ⟨S, L S⟩`. -/
theorem sheaf_laplacian_energy_descent {N : ℕ}
    (L : Matrix (Fin N) (Fin N) ℝ) (hL_symm : Lᵀ = L)
    (Λ : ℝ) (hΛ : 0 < Λ)
    (h_op : ∀ v : Fin N → ℝ, dotProduct (L.mulVec v) (L.mulVec v) ≤ Λ * dotProduct v (L.mulVec v))
    (η : ℝ) (hη0 : 0 ≤ η) (hη_hi : η ≤ 2 / Λ)
    (S : Fin N → ℝ) :
    let S' : Fin N → ℝ := S - η • L.mulVec S
    dotProduct S' (L.mulVec S') ≤ dotProduct S (L.mulVec S) := by
  intro S'
  let g : Fin N → ℝ := L.mulVec S
  have hLS' : L.mulVec S' = g - η • L.mulVec g := by
    simp [S', g, Matrix.mulVec_sub, Matrix.mulVec_smul]
  have hsym1 : dotProduct S (L.mulVec g) = dotProduct g g := by
    rw [dotProduct_comm, dotProduct_mulVec_transpose, hL_symm, dotProduct_comm]
  have hsym2 : dotProduct g (L.mulVec S) = dotProduct g g := rfl
  have hexp : dotProduct S' (L.mulVec S') =
      dotProduct S (L.mulVec S) - 2 * η * dotProduct g g + η ^ 2 * dotProduct g (L.mulVec g) := by
    rw [hLS']
    simp only [S', dotProduct_sub, sub_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, hsym1]
    ring
  -- Deduce `⟨g, L g⟩ ≤ Λ ⟨g, g⟩` from Cauchy-Schwarz + `h_op g` (`⟨L g, L g⟩ ≤ Λ ⟨g, L g⟩`)!
  have h_glg_nonneg : 0 ≤ dotProduct g (L.mulVec g) := by
    have h1 := h_op g
    have h2 : 0 ≤ dotProduct (L.mulVec g) (L.mulVec g) := by
      simp only [dotProduct]; exact Finset.sum_nonneg (fun k _ => mul_self_nonneg _)
    nlinarith
  have h_cs : (dotProduct g (L.mulVec g)) ^ 2 ≤ dotProduct g g * dotProduct (L.mulVec g) (L.mulVec g) := by
    -- Standard finite Cauchy-Schwarz via discriminant of `t ↦ ‖t • g + L g‖² ≥ 0`
    have hquad : ∀ t : ℝ, 0 ≤ t ^ 2 * dotProduct g g + 2 * t * dotProduct g (L.mulVec g) +
        dotProduct (L.mulVec g) (L.mulVec g) := by
      intro t
      have hn : 0 ≤ dotProduct (t • g + L.mulVec g) (t • g + L.mulVec g) := by
        simp only [dotProduct]; exact Finset.sum_nonneg (fun k _ => mul_self_nonneg _)
      have heq : dotProduct (t • g + L.mulVec g) (t • g + L.mulVec g) =
          t ^ 2 * dotProduct g g + 2 * t * dotProduct g (L.mulVec g) +
          dotProduct (L.mulVec g) (L.mulVec g) := by
        simp only [dotProduct_add, add_dotProduct, dotProduct_smul, smul_dotProduct, smul_eq_mul, dotProduct_comm (L.mulVec g) g]
        ring
      linarith
    by_cases hgg : dotProduct g g = 0
    · have hg0 : ∀ k : Fin N, g k = 0 := by
        have hsum : ∑ k : Fin N, (g k) ^ 2 = 0 := by simpa [dotProduct, sq] using hgg
        intro k
        exact sq_eq_zero_iff.mp ((Finset.sum_eq_zero_iff_of_nonneg (fun i _ => sq_nonneg _)).mp hsum k (Finset.mem_univ k))
      have hglg0 : dotProduct g (L.mulVec g) = 0 := by simp [dotProduct, hg0]
      rw [hglg0, hgg]; norm_num
    · have hgg_pos : 0 < dotProduct g g :=
        lt_of_le_of_ne (by simp only [dotProduct]; exact Finset.sum_nonneg (fun k _ => mul_self_nonneg _)) (Ne.symm hgg)
      have hq := hquad (-(dotProduct g (L.mulVec g)) / dotProduct g g)
      have hmul : 0 ≤ dotProduct g g * ((-(dotProduct g (L.mulVec g)) / dotProduct g g) ^ 2 * dotProduct g g +
          2 * (-(dotProduct g (L.mulVec g)) / dotProduct g g) * dotProduct g (L.mulVec g) +
          dotProduct (L.mulVec g) (L.mulVec g)) := mul_nonneg (le_of_lt hgg_pos) hq
      have hsimp : dotProduct g g * ((-(dotProduct g (L.mulVec g)) / dotProduct g g) ^ 2 * dotProduct g g +
          2 * (-(dotProduct g (L.mulVec g)) / dotProduct g g) * dotProduct g (L.mulVec g) +
          dotProduct (L.mulVec g) (L.mulVec g)) =
          dotProduct g g * dotProduct (L.mulVec g) (L.mulVec g) - (dotProduct g (L.mulVec g)) ^ 2 := by
        field_simp [ne_of_gt hgg_pos]; ring
      linarith
  have h_glg_le : dotProduct g (L.mulVec g) ≤ Λ * dotProduct g g := by
    by_cases h0 : dotProduct g (L.mulVec g) = 0
    · rw [h0]
      exact mul_nonneg (le_of_lt hΛ) (by simp only [dotProduct]; exact Finset.sum_nonneg (fun k _ => mul_self_nonneg _))
    · have hpos : 0 < dotProduct g (L.mulVec g) := lt_of_le_of_ne h_glg_nonneg (Ne.symm h0)
      have hgg_nn : 0 ≤ dotProduct g g := by
        simp only [dotProduct]; exact Finset.sum_nonneg (fun k _ => mul_self_nonneg _)
      have hstep : (dotProduct g (L.mulVec g)) ^ 2 ≤ dotProduct g g * (Λ * dotProduct g (L.mulVec g)) :=
        le_trans h_cs (mul_le_mul_of_nonneg_left (h_op g) hgg_nn)
      nlinarith
  have hηΛ : η * Λ ≤ 2 := (le_div_iff₀ hΛ).mp hη_hi
  have hgg_nn : 0 ≤ dotProduct g g := by
    simp only [dotProduct]; exact Finset.sum_nonneg (fun k _ => mul_self_nonneg _)
  rw [hexp]
  have hbound : η ^ 2 * dotProduct g (L.mulVec g) ≤ η ^ 2 * (Λ * dotProduct g g) :=
    mul_le_mul_of_nonneg_left h_glg_le (sq_nonneg η)
  have hneg : η * (η * Λ - 2) * dotProduct g g ≤ 0 :=
    mul_nonpos_of_nonpos_of_nonneg (mul_nonpos_of_nonneg_of_nonpos hη0 (by linarith)) hgg_nn
  linarith

end SGC.Bio.CayleySheaf
