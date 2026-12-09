/-
Copyright (c) 2026 SGC Project. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: SGC Formalization Team
-/
import SGC.Bio.HermiteWasserstein
import SGC.Bio.CayleySheaf
import SGC.Bio.SemidirectB1

/-!
# Master Certification Statement for `SGC.Bio` (`CellGemma ⋉ sgc_sheaf`, Directive `0226d`)

Imports and axiom-audits all headline machine-checked theorems certifying the Layer-0
Hermite–Gaussian distributional fiber, Cayley orthogonal cellular sheaf, zero-anchor
orthogonal pass-through, and two-sided `B1` abstention geometry.
-/

namespace SGC.Bio

export HermiteWasserstein (
  discrete_wasserstein_parseval
  mean_and_variance_mode_separation
  clamp_nonexpansive
  sort_rearrangement_nonexpansive
  monotone_nonneg_projection_nonexpansive
)

export CayleySheaf (
  cayley_one_add_isUnit
  cayley_orthogonal
  cayley_preserves_norm
  sheaf_coboundary_nonneg
  sheaf_coboundary_zero_iff_flat
  sheaf_coboundary_gauge_invariant
  sheaf_laplacian_energy_descent
)

export SemidirectB1 (
  orthogonal_projection_pythagorean
  spectral_defect_ratio_mem_unit
  zero_anchor_passthrough_orthogonal_shrinkage
  twosided_b1_apathy_lower_bound
)

#print axioms SGC.Bio.HermiteWasserstein.discrete_wasserstein_parseval
#print axioms SGC.Bio.HermiteWasserstein.mean_and_variance_mode_separation
#print axioms SGC.Bio.HermiteWasserstein.clamp_nonexpansive
#print axioms SGC.Bio.HermiteWasserstein.sort_rearrangement_nonexpansive
#print axioms SGC.Bio.HermiteWasserstein.monotone_nonneg_projection_nonexpansive

#print axioms SGC.Bio.CayleySheaf.cayley_one_add_isUnit
#print axioms SGC.Bio.CayleySheaf.cayley_orthogonal
#print axioms SGC.Bio.CayleySheaf.cayley_preserves_norm
#print axioms SGC.Bio.CayleySheaf.sheaf_coboundary_nonneg
#print axioms SGC.Bio.CayleySheaf.sheaf_coboundary_zero_iff_flat
#print axioms SGC.Bio.CayleySheaf.sheaf_coboundary_gauge_invariant
#print axioms SGC.Bio.CayleySheaf.sheaf_laplacian_energy_descent

#print axioms SGC.Bio.SemidirectB1.orthogonal_projection_pythagorean
#print axioms SGC.Bio.SemidirectB1.spectral_defect_ratio_mem_unit
#print axioms SGC.Bio.SemidirectB1.zero_anchor_passthrough_orthogonal_shrinkage
#print axioms SGC.Bio.SemidirectB1.twosided_b1_apathy_lower_bound

end SGC.Bio
