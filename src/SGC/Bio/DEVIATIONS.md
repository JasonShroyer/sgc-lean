# Formalization Correspondence & Deviations Ledger (`SGC.Bio`, Directive `0226d`)

## 1. Exact Python-to-Lean Correspondence (`C:\forge\sgc-bio` ↔ `src/SGC/Bio/`)

| Python Component (`C:\forge\sgc-bio\src\sgc_bio\`) | Lean 4 Module & Certified Theorems (`src/SGC/Bio/`) |
|---|---|
| `sgc_sheaf.py :: HermiteQuantileFiber` (`M=64` equal-mass quantile grid, thin QR orthonormalization with `psi_0 == 1`) | `HermiteWasserstein.lean`: `discrete_wasserstein_parseval`, `mean_and_variance_mode_separation` |
| `sgc_sheaf.py :: HermiteQuantileFiber.decode_quantiles` (`torch.sort(torch.clamp(alpha @ B.T, min=0))`) | `HermiteWasserstein.lean`: `clamp_nonexpansive`, `sort_rearrangement_nonexpansive`, `monotone_nonneg_projection_nonexpansive` |
| `sgc_sheaf.py :: OrthogonalSheafLayer.transport_matrices` (`P = solve(I + A, I - A)`, `A = (S - S^T)/2`) | `CayleySheaf.lean`: `cayley_one_add_isUnit`, `cayley_orthogonal`, `cayley_preserves_norm` |
| `sgc_sheaf.py :: OrthogonalSheafLayer.coboundary_energy` & `forward` (sheaf diffusion steps) | `CayleySheaf.lean`: `sheaf_coboundary_nonneg`, `sheaf_coboundary_zero_iff_flat`, `sheaf_coboundary_gauge_invariant`, `sheaf_laplacian_energy_descent` |
| `sgc_sheaf.py :: CellGemmaSGCModel.forward` (SVD projection `U_r U_r^T` & zero-anchor `soft_thresh` pass-through) | `SemidirectB1.lean`: `orthogonal_projection_pythagorean`, `spectral_defect_ratio_mem_unit`, `zero_anchor_passthrough_orthogonal_shrinkage` |
| `b1_radar.py :: B1AbstentionRadar.score` (two-sided `max(z_OOD, w * z_apathy)` abstention gate) | `SemidirectB1.lean`: `twosided_b1_apathy_lower_bound` |

## 2. Explicit Scope Boundaries & Deviations (Outside Formal Certification)

1. **Discrete `M`-Grid vs. Continuous `L^2(R, gamma)` Limit:**
   `HermiteWasserstein.lean` certifies exact finite-grid discrete Parseval isometry on the equal-mass `M`-quantile grid (`M = 64` in PyTorch) under exact QR orthonormality `(1/M) Psi^T Psi = I_K`. It does not formalize the continuous `M -> infinity` Riemann-sum convergence of empirical quantile grids to continuous `W_2^2(P, Q)` or the continuous Ornstein–Uhlenbeck Hermite completeness theorem.
2. **Exact Real Arithmetic vs. Floating-Point (`float32` / `bfloat16`):**
   All Lean theorems are proved over exact `R`. PyTorch execution uses `float32` for `sgc_sheaf` and `bfloat16` for frozen `google/cellgemma-e4b` generation, introducing standard IEEE-754 rounding (`~1e-6` in QR/Cayley solves, tested numerically in `tests/test_sgc_sheaf.py`).
3. **Symmetric Normalized Sheaf Laplacian vs. Row-Normalized Diffusion:**
   `sheaf_laplacian_energy_descent` proves exact monotone energy descent for a symmetric PSD sheaf Laplacian `L` (`L^T = L`) under step size `0 <= eta <= 2 / Lambda`. In `OrthogonalSheafLayer.forward`, incoming edge weights are degree-normalized per destination node (row-normalized random-walk sheaf Laplacian), which matches the symmetric Laplacian on regular/balanced degree graphs and empirically decreases coboundary energy under small learned `eta < 0.45`.
4. **Empirical Generalization, SGD Convergence & Calibration:**
   Statistical generalization on held-out Norman CRISPRa splits, 5-fold CV hyperparameter selection (`ortho_gamma`, `ortho_tau`, `apathy_weight`), and Active CEGIS sample-efficiency curves are empirical properties evaluated in `0226a-c`, not formal theorems.
5. **Repo Anchor Note:**
   The local `sgc-lean` checkout (`C:\Lean4 Projects`) contains `src/SGC/Bridge/Discretization.lean` and `src/SGC/InformationGeometry/SchurCoherenceHorizon.lean` (no `HermiteGaussianCanonical.lean` file exists on this branch); `SGC.Bio` stands cleanly on Mathlib `v4.25.2` with zero modifications to existing `SGC` files.
