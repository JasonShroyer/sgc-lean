/-
Copyright (c) 2026 SGC Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SGC Formalization Team
-/
import Mathlib.Data.Matrix.Mul
import Mathlib.Data.Real.Basic
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic

/-!
# Discrete Hermite–Wasserstein Parseval Isometry & Monotone Non-Negative Inversion

Certifies the exact finite-grid quantile representation implemented in
`sgc_bio.sgc_sheaf.HermiteQuantileFiber`:

1. **`discrete_wasserstein_parseval`:** On an equal-mass `M`-point quantile grid, any matrix
   `Ψ : Matrix (Fin M) (Fin K) ℝ` satisfying `(1 / M) • (Ψᵀ * Ψ) = 1` gives exact
   `discreteW2Sq (Ψ.mulVec α) (Ψ.mulVec β) = ∑ k, (α k - β k)^2`.
2. **`mean_and_variance_mode_separation`:** When column `0` is constant `1`, the empirical
   mean equals `α 0` identically and the empirical variance equals `∑ k ≠ 0, (α k)^2`.
3. **`clamp_nonexpansive`**, **`sort_rearrangement_nonexpansive`**, and
   **`monotone_nonneg_projection_nonexpansive`:** Clamping `max 0 ·` and sorting (`Tuple.sort`)
   are 1-Lipschitz contractions in `discreteW2Sq` against any non-negative monotone ground truth.
-/

namespace SGC.Bio.HermiteWasserstein

open scoped BigOperators Matrix

/-- Equal-mass discrete squared 2-Wasserstein distance on an `M`-point quantile grid. -/
noncomputable def discreteW2Sq {M : ℕ} (q r : Fin M → ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, (q m - r m) ^ 2

/-- Empirical equal-mass mean on an `M`-point quantile grid. -/
noncomputable def discreteMean {M : ℕ} (q : Fin M → ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, q m

/-- Empirical equal-mass variance on an `M`-point quantile grid. -/
noncomputable def discreteVar {M : ℕ} (q : Fin M → ℝ) : ℝ :=
  (1 / (M : ℝ)) * ∑ m : Fin M, (q m - discreteMean q) ^ 2

private lemma sum_sq_eq_dotProduct {N : ℕ} (v : Fin N → ℝ) :
    ∑ i : Fin N, (v i) ^ 2 = dotProduct v v := by
  simp [dotProduct, sq]

private lemma dotProduct_mulVec_gram {M K : ℕ} (Ψ : Matrix (Fin M) (Fin K) ℝ) (u v : Fin K → ℝ) :
    dotProduct (Ψ.mulVec u) (Ψ.mulVec v) = dotProduct u ((Ψᵀ * Ψ).mulVec v) := by
  simp only [dotProduct, Matrix.mulVec, Matrix.transpose_apply, Matrix.mul_apply]
  calc ∑ m : Fin M, (∑ i : Fin K, Ψ m i * u i) * (∑ j : Fin K, Ψ m j * v j)
      = ∑ i : Fin K, u i * ∑ j : Fin K, (∑ m : Fin M, Ψ m i * Ψ m j) * v j := by
          simp_rw [Finset.sum_mul, Finset.mul_sum]
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro i _
          rw [Finset.sum_comm]
          apply Finset.sum_congr rfl; intro j _
          apply Finset.sum_congr rfl; intro m _
          ring

/-- Exact discrete Parseval–Wasserstein isometry for any `(1/M)`-orthonormal quantile basis `Ψ`. -/
theorem discrete_wasserstein_parseval {M K : ℕ}
    (Ψ : Matrix (Fin M) (Fin K) ℝ)
    (h_orth : (1 / (M : ℝ)) • (Ψᵀ * Ψ) = 1)
    (α β : Fin K → ℝ) :
    discreteW2Sq (Ψ.mulVec α) (Ψ.mulVec β) = ∑ k : Fin K, (α k - β k) ^ 2 := by
  have hsub : (fun m => (Ψ.mulVec α) m - (Ψ.mulVec β) m) = Ψ.mulVec (α - β) := by
    funext m
    simpa [Pi.sub_apply] using (congr_fun (Matrix.mulVec_sub Ψ α β) m).symm
  unfold discreteW2Sq
  rw [show (∑ m : Fin M, (Ψ.mulVec α m - Ψ.mulVec β m) ^ 2) =
      dotProduct (Ψ.mulVec (α - β)) (Ψ.mulVec (α - β)) by
        rw [← sum_sq_eq_dotProduct]; congr 1; funext m; rw [← hsub]]
  rw [dotProduct_mulVec_gram, ← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec, h_orth, Matrix.one_mulVec]
  rw [← sum_sq_eq_dotProduct]
  rfl

/-- Exact mean and variance mode separation when column `0` of the orthonormal basis is constant `1`. -/
theorem mean_and_variance_mode_separation {M K : ℕ} (hK : 0 < K)
    (Ψ : Matrix (Fin M) (Fin K) ℝ)
    (h_orth : (1 / (M : ℝ)) • (Ψᵀ * Ψ) = 1)
    (h_col0 : ∀ m : Fin M, Ψ m ⟨0, hK⟩ = 1)
    (α : Fin K → ℝ) :
    discreteMean (Ψ.mulVec α) = α ⟨0, hK⟩ ∧
    discreteVar (Ψ.mulVec α) = ∑ k ∈ Finset.univ.erase ⟨0, hK⟩, (α k) ^ 2 := by
  let k0 : Fin K := ⟨0, hK⟩
  have h_one_eq : (fun _ : Fin M => (1 : ℝ)) = Ψ.mulVec (Pi.single k0 (1 : ℝ)) := by
    funext m
    simp [Matrix.mulVec, dotProduct, Pi.single_apply, k0, h_col0 m]
  have h_mean : discreteMean (Ψ.mulVec α) = α k0 := by
    unfold discreteMean
    have hsum : ∑ m : Fin M, (Ψ.mulVec α) m = dotProduct (fun _ : Fin M => (1 : ℝ)) (Ψ.mulVec α) := by
      simp [dotProduct]
    rw [hsum, h_one_eq, dotProduct_mulVec_gram, ← smul_eq_mul, ← dotProduct_smul, ← Matrix.smul_mulVec, h_orth, Matrix.one_mulVec]
    simp [dotProduct, Pi.single_apply]
  refine ⟨h_mean, ?_⟩
  unfold discreteVar
  rw [h_mean]
  let β : Fin K → ℝ := Pi.single k0 (α k0)
  have hβ : Ψ.mulVec β = fun _ : Fin M => α k0 := by
    funext m
    simp [β, Matrix.mulVec, dotProduct, Pi.single_apply, k0, h_col0 m]
  have hvar_eq : (1 / (M : ℝ)) * ∑ m : Fin M, (Ψ.mulVec α m - α k0) ^ 2 =
      discreteW2Sq (Ψ.mulVec α) (Ψ.mulVec β) := by
    unfold discreteW2Sq
    congr 1
    apply Finset.sum_congr rfl; intro m _
    rw [hβ]
  rw [hvar_eq, discrete_wasserstein_parseval Ψ h_orth α β]
  rw [← Finset.add_sum_erase Finset.univ (fun k => (α k - β k) ^ 2) (Finset.mem_univ k0)]
  have h0 : (α k0 - β k0) ^ 2 = 0 := by simp [β]
  rw [h0, zero_add]
  apply Finset.sum_congr rfl
  intro k hk
  have hne : k ≠ k0 := (Finset.mem_erase.mp hk).1
  simp [β, Pi.single_eq_of_ne hne]

/-- Pointwise non-negative clamping `max 0 ·` is 1-Lipschitz in `discreteW2Sq` against any `r ≥ 0`. -/
theorem clamp_nonexpansive {M : ℕ} (q r : Fin M → ℝ) (hr : ∀ m, 0 ≤ r m) :
    discreteW2Sq (fun m => max 0 (q m)) r ≤ discreteW2Sq q r := by
  unfold discreteW2Sq
  have hM : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
  apply mul_le_mul_of_nonneg_left _ hM
  apply Finset.sum_le_sum
  intro m _
  dsimp only
  have hrm := hr m
  rcases le_total 0 (q m) with hq | hq
  · simp [max_eq_right hq]
  · rw [max_eq_left hq]
    nlinarith

private lemma inversion_swap_increases_inner {M : ℕ} (a b : Fin M → ℝ)
    (hb : Monotone b) {i j : Fin M} (hij : i < j) (hinv : a j < a i) :
    ∑ m : Fin M, a m * b m ≤ ∑ m : Fin M, a (Equiv.swap i j m) * b m := by
  have hne : i ≠ j := ne_of_lt hij
  have hsplit : ∀ f : Fin M → ℝ,
      ∑ m : Fin M, f m = f i + f j + ∑ m ∈ (Finset.univ.erase i).erase j, f m := by
    intro f
    have hj_mem : j ∈ Finset.univ.erase i := Finset.mem_erase.mpr ⟨hne.symm, Finset.mem_univ j⟩
    rw [← Finset.add_sum_erase Finset.univ f (Finset.mem_univ i)]
    rw [← Finset.add_sum_erase (Finset.univ.erase i) f hj_mem]
    ring
  rw [hsplit (fun m => a m * b m), hsplit (fun m => a (Equiv.swap i j m) * b m)]
  have hrest : ∑ m ∈ (Finset.univ.erase i).erase j, a (Equiv.swap i j m) * b m =
      ∑ m ∈ (Finset.univ.erase i).erase j, a m * b m := by
    apply Finset.sum_congr rfl
    intro m hm
    have hmj : m ≠ j := (Finset.mem_erase.mp hm).1
    have hmi : m ≠ i := (Finset.mem_erase.mp (Finset.mem_erase.mp hm).2).1
    rw [Equiv.swap_apply_of_ne_of_ne hmi hmj]
  rw [hrest, Equiv.swap_apply_left, Equiv.swap_apply_right]
  have hbij : b i ≤ b j := hb (le_of_lt hij)
  nlinarith

/-- Any non-monotone sequence on `Fin M` has an adjacent inversion `(i, i+1)`. -/
private lemma exists_adjacent_inversion {M : ℕ} (a : Fin M → ℝ) (hnot : ¬ Monotone a) :
    ∃ (i j : Fin M), i.val + 1 = j.val ∧ a j < a i := by
  by_contra hno
  push_neg at hno
  apply hnot
  intro x y hxy
  have hstep : ∀ d : ℕ, ∀ u v : Fin M, u.val + d = v.val → a u ≤ a v := by
    intro d
    induction d with
    | zero =>
      intro u v huv
      have : u = v := Fin.ext (by omega)
      subst this; exact le_rfl
    | succ d ih =>
      intro u v huv
      have hw_lt : u.val + d < M := by omega
      let w : Fin M := ⟨u.val + d, hw_lt⟩
      have h1 : a u ≤ a w := ih u w rfl
      have h2 : a w ≤ a v := hno w v (by simp [w]; omega)
      exact le_trans h1 h2
  exact hstep (y.val - x.val) x y (by omega)

/-- Finite Rearrangement Inequality via clean adjacent-inversion induction. -/
theorem rearrangement_ineq {M : ℕ} (q r : Fin M → ℝ) (hr : Monotone r)
    (σ : Equiv.Perm (Fin M)) (hσ : Monotone (q ∘ σ)) :
    ∑ m : Fin M, q m * r m ≤ ∑ m : Fin M, q (σ m) * r m := by
  let s : Fin M → ℝ := q ∘ σ
  have hs : Monotone s := hσ
  have h_main : ∀ n : ℕ, ∀ τ : Equiv.Perm (Fin M),
      (Finset.univ.filter fun p : Fin M × Fin M => p.1 < p.2 ∧ s (τ p.2) < s (τ p.1)).card = n →
      ∑ m : Fin M, s (τ m) * r m ≤ ∑ m : Fin M, s m * r m := by
    intro n
    induction n using Nat.strong_induction_on with
    | h n ih =>
      intro τ hcard
      by_cases hmono : Monotone (s ∘ τ)
      · -- Zero inversions: two monotone permutations of the same values are equal pointwise!
        have hcard_eq : ∀ c : ℝ, (Finset.univ.filter fun m => s (τ m) ≤ c).card =
            (Finset.univ.filter fun m => s m ≤ c).card := by
          intro c
          refine Finset.card_bij (fun m _ => τ m) ?_ ?_ ?_
          · intro m hm; simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm ⊢; exact hm
          · intro a _ b _ hab; exact τ.injective hab
          · intro m hm
            exact ⟨τ.symm m, by simp only [Finset.mem_filter, Finset.mem_univ, true_and, Equiv.apply_symm_apply] at hm ⊢; exact hm, by simp⟩
        have hperm_eq : ∀ i : Fin M, s (τ i) = s i := by
          intro i
          by_contra hne
          rcases lt_or_gt_of_ne hne with hlt | hgt
          · have h1 : i.val + 1 ≤ (Finset.univ.filter fun m : Fin M => s (τ m) ≤ s (τ i)).card := by
              have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun m : Fin M => s (τ m) ≤ s (τ i)) := by
                intro m hm; simp only [Finset.mem_Iic] at hm
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hmono hm
              have hc := Finset.card_le_card hsub
              rw [Fin.card_Iic] at hc; exact hc
            have h2 : (Finset.univ.filter fun m : Fin M => s m ≤ s (τ i)).card ≤ i.val := by
              have hsub : Finset.univ.filter (fun m : Fin M => s m ≤ s (τ i)) ⊆ Finset.Iio i := by
                intro m hm
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
                simp only [Finset.mem_Iio]
                by_contra hge; push_neg at hge
                have hsm : s i ≤ s m := hs hge
                linarith
              have hc := Finset.card_le_card hsub
              rw [Fin.card_Iio] at hc; exact hc
            have hce := hcard_eq (s (τ i))
            omega
          · have h1 : i.val + 1 ≤ (Finset.univ.filter fun m : Fin M => s m ≤ s i).card := by
              have hsub : Finset.Iic i ⊆ Finset.univ.filter (fun m : Fin M => s m ≤ s i) := by
                intro m hm; simp only [Finset.mem_Iic] at hm
                simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact hs hm
              have hc := Finset.card_le_card hsub
              rw [Fin.card_Iic] at hc; exact hc
            have h2 : (Finset.univ.filter fun m : Fin M => s (τ m) ≤ s i).card ≤ i.val := by
              have hsub : Finset.univ.filter (fun m : Fin M => s (τ m) ≤ s i) ⊆ Finset.Iio i := by
                intro m hm
                simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hm
                simp only [Finset.mem_Iio]
                by_contra hge; push_neg at hge
                have hsm : s (τ i) ≤ s (τ m) := hmono hge
                linarith
              have hc := Finset.card_le_card hsub
              rw [Fin.card_Iio] at hc; exact hc
            have hce := hcard_eq (s i)
            omega
        simp_rw [hperm_eq]
        exact le_rfl
      · -- Adjacent inversion swap `(i, j)` with `i.val + 1 = j.val` strictly drops inversion count by 1!
        rcases exists_adjacent_inversion (s ∘ τ) hmono with ⟨i, j, hadj, hinv⟩
        have hij : i < j := Fin.lt_def.mpr (by omega)
        let sw := Equiv.swap i j
        let τ_next : Equiv.Perm (Fin M) := sw.trans τ
        have hstep : ∑ m : Fin M, s (τ m) * r m ≤ ∑ m : Fin M, s (τ_next m) * r m := by
          simpa [τ_next, sw] using inversion_swap_increases_inner (fun m => s (τ m)) r hr hij hinv
        let invSet := fun π : Equiv.Perm (Fin M) =>
          Finset.univ.filter fun p : Fin M × Fin M => p.1 < p.2 ∧ s (π p.2) < s (π p.1)
        -- Under adjacent swap `sw = swap i j`, the map `(x, y) ↦ (sw x, sw y)` is an injection
        -- from `invSet τ_next` into `(invSet τ).erase (i, j)`!
        let f : Fin M × Fin M → Fin M × Fin M := fun p => (sw p.1, sw p.2)
        have h_card_lt : (invSet τ_next).card < (invSet τ).card := by
          have hf_maps : ∀ p ∈ invSet τ_next, f p ∈ (invSet τ).erase (i, j) := by
            intro ⟨x, y⟩ hp
            simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and] at hp
            rcases hp with ⟨hxy, hinv'⟩
            simp only [f, Finset.mem_erase, invSet, Finset.mem_filter, Finset.mem_univ, true_and]
            have hne_ij : (sw x, sw y) ≠ (i, j) := by
              intro h
              rcases Prod.mk.inj h with ⟨hx_eq, hy_eq⟩
              have hx : x = j := by
                have := congr_arg sw hx_eq
                simpa [sw] using this
              have hy : y = i := by
                have := congr_arg sw hy_eq
                simpa [sw] using this
              rw [hx, hy] at hxy
              exact lt_asymm hij hxy
            have hlt_sw : sw x < sw y := by
              by_cases hxi : x = i
              · by_cases hyj : y = j
                · rw [hxi, hyj] at hinv'
                  have : s (τ i) < s (τ j) := by simpa [τ_next, sw] using hinv'
                  exact absurd this (lt_asymm hinv)
                · rw [hxi] at hxy ⊢
                  have hy_gt : j < y := Fin.lt_def.mpr (by have := Fin.lt_def.mp hxy; have : y.val ≠ j.val := fun hv => hyj (Fin.ext hv); omega)
                  have hsy : sw y = y := Equiv.swap_apply_of_ne_of_ne (ne_of_gt hxy) hyj
                  rw [Equiv.swap_apply_left, hsy]; exact hy_gt
              · by_cases hxj : x = j
                · rw [hxj] at hxy ⊢
                  have hyi : y ≠ i := ne_of_gt (lt_trans hij hxy)
                  have hyj : y ≠ j := ne_of_gt hxy
                  rw [Equiv.swap_apply_right, Equiv.swap_apply_of_ne_of_ne hyi hyj]
                  exact lt_trans hij hxy
                · rw [Equiv.swap_apply_of_ne_of_ne hxi hxj]
                  by_cases hyi : y = i
                  · rw [hyi] at hxy ⊢; rw [Equiv.swap_apply_left]; exact lt_trans hxy hij
                  · by_cases hyj : y = j
                    · rw [hyj] at hxy ⊢
                      have hx_lt : x < i := Fin.lt_def.mpr (by have := Fin.lt_def.mp hxy; have : x.val ≠ i.val := fun hv => hxi (Fin.ext hv); omega)
                      rw [Equiv.swap_apply_right]; exact hx_lt
                    · rw [Equiv.swap_apply_of_ne_of_ne hyi hyj]; exact hxy
            exact ⟨hne_ij, hlt_sw, by simpa [τ_next, sw] using hinv'⟩
          have hf_inj : Set.InjOn f (invSet τ_next) := by
            intro ⟨x1, y1⟩ _ ⟨x2, y2⟩ _ h
            simp only [f, Prod.mk.injEq] at h
            exact Prod.ext (sw.injective h.1) (sw.injective h.2)
          have h_le := Finset.card_le_card_of_injOn f hf_maps hf_inj
          have h_mem_ij : (i, j) ∈ invSet τ := by
            simp only [invSet, Finset.mem_filter, Finset.mem_univ, true_and]
            exact ⟨hij, hinv⟩
          have h_er := Finset.card_erase_lt_of_mem h_mem_ij
          exact lt_of_le_of_lt h_le h_er
        rw [hcard] at h_card_lt
        exact le_trans hstep (ih (invSet τ_next).card h_card_lt τ_next rfl)
  have hres := h_main _ σ.symm rfl
  simpa [s] using hres

/-- Sorting rearrangement is 1-Lipschitz in `discreteW2Sq` against any monotone quantile vector `r`. -/
theorem sort_rearrangement_nonexpansive {M : ℕ} (q r : Fin M → ℝ) (hr : Monotone r)
    (σ : Equiv.Perm (Fin M)) (hσ : Monotone (q ∘ σ)) :
    discreteW2Sq (q ∘ σ) r ≤ discreteW2Sq q r := by
  unfold discreteW2Sq
  have hM : (0 : ℝ) ≤ 1 / (M : ℝ) := by positivity
  apply mul_le_mul_of_nonneg_left _ hM
  have hexp : ∀ a : Fin M → ℝ,
      ∑ m : Fin M, (a m - r m) ^ 2 =
        (∑ m : Fin M, (a m) ^ 2) + (∑ m : Fin M, (r m) ^ 2) - 2 * ∑ m : Fin M, a m * r m := by
    intro a
    have hpt : ∀ m, (a m - r m) ^ 2 = (a m) ^ 2 + (r m) ^ 2 - 2 * (a m * r m) := fun m => by ring
    simp_rw [hpt, Finset.sum_sub_distrib, Finset.sum_add_distrib, ← Finset.mul_sum]
  rw [hexp (q ∘ σ), hexp q]
  have hsq : ∑ m : Fin M, ((q ∘ σ) m) ^ 2 = ∑ m : Fin M, (q m) ^ 2 :=
    Equiv.sum_comp σ (fun m => (q m) ^ 2)
  rw [hsq]
  have hre : ∑ m : Fin M, q m * r m ≤ ∑ m : Fin M, (q ∘ σ) m * r m :=
    rearrangement_ineq q r hr σ hσ
  linarith

/-- Master Gap-1 Theorem (`HermiteQuantileFiber.decode_quantiles` non-expansiveness):
Pointwise non-negative clamping followed by monotone sorting (`Tuple.sort`) strictly never increases
`discreteW2Sq` error against any valid non-negative monotone ground-truth quantile vector `r`. -/
theorem monotone_nonneg_projection_nonexpansive {M : ℕ} (q r : Fin M → ℝ)
    (hr_nonneg : ∀ m, 0 ≤ r m) (hr_mono : Monotone r) :
    let q_clamped : Fin M → ℝ := fun m => max 0 (q m)
    let q_proj : Fin M → ℝ := q_clamped ∘ Tuple.sort q_clamped
    discreteW2Sq q_proj r ≤ discreteW2Sq q r := by
  intro q_clamped q_proj
  have h1 : discreteW2Sq q_proj r ≤ discreteW2Sq q_clamped r :=
    sort_rearrangement_nonexpansive q_clamped r hr_mono (Tuple.sort q_clamped) (Tuple.monotone_sort q_clamped)
  have h2 : discreteW2Sq q_clamped r ≤ discreteW2Sq q r :=
    clamp_nonexpansive q r hr_nonneg
  exact le_trans h1 h2

end SGC.Bio.HermiteWasserstein
