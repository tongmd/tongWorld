# Continuum formalization checkpoint — 2026-12-02

This is an author implementation checkpoint. Kernel compilation and independent source review are separate evidence. All declarations below use mathlib v4.19.0 and contain no new axioms, `sorry`, or `admit`. The root agent owns the integrated primary rebuild.

Update: the later [EH closure checkpoint](continuum-eh-closure.md) supersedes the mathematical obligations numbered 2–5 below. The complete sourced Einstein equation now has the actual local variational chain. The full two-field action is covered separately by the hash-bound [independent action review](continuum-review-two-field-action.md). The latest GaussianMoments source, including both normalized-corollary additions, also replayed successfully on the secondary compiler on 2026-12-02, closing item 6. This earlier snapshot is retained as historical evidence.

## Executable scope

- Arbitrary-dimensional continuous Gaussian determinant normalization, source integral, moments/covariance, and unique differential-entropy maximization.
- Actual finite-matrix heat semigroup and entrywise improper resolvent integral.
- Actual arbitrary-dimensional Fisher action variation, coordinate/Frechet derivative agreement, local Madelung equivalence and density continuity.
- Actual C² Maxwell gauge invariance/Bianchi, action first variation, smooth-test stationarity to pointwise Maxwell equations, and Lorenz wave decomposition.
- Actual scalar Klein–Gordon action variation, stationarity to pointwise PDE, WKB differential expansion, punctured semiclassical limit, and eikonal necessity.
- Actual matrix determinant, log determinant, covariant/contravariant volume, and inverse-matrix derivatives.
- Actual Ricci variation for an affine connection perturbation and its covariant Palatini rewriting.
- Actual Levi–Civita construction, torsion freedom, metric compatibility, and affine metric perturbation derivative.
- Quantified heat expansion to regulated coefficient integrals, retaining a proved logarithmic remainder bound.

## Remaining mathematical obligations

1. The small-time heat coefficient theorem itself is an imported analytical result, not derived by these modules. The regulated consequences are kernel checked conditional on its explicit quantified expansion.
2. The actual Ricci variation theorem uses an affine connection perturbation. The actual Levi–Civita derivative theorem uses an affine metric perturbation. Their composition through the nonlinear metric-to-connection map still requires the mixed spatial/parameter derivative regularity argument.
3. Contract the Palatini identity using the compatible inverse metric and prove its equality to a volume-weighted ordinary divergence.
4. Justify differentiation of the full Einstein–Hilbert integral on a nondegenerate metric neighborhood and eliminate the boundary contribution under explicit support/boundary conditions.
5. Apply the tensor-valued fundamental lemma to the metric variation and close the full Einstein equation with matter conventions. The current modules do not claim this full chain.
6. GaussianMoments had passed before two normalized mean/covariance corollaries and cosmetic cleanup. Parent was asked to include the latest source in its primary final rebuild.

## Sources and latest compiler evidence

### ContinuousEntropy
- Source SHA-256: `8a663d62d467fe0fb48b9f611c58c4375aeeafd4df3c15675f42487a33379e7e`
- Public declarations: `densityKL_nonneg`, `densityKL_eq_zero_iff`, `continuous_gibbs_identity`, `continuous_gibbs_maximum_entropy`
- Earlier successful compilation predates per-command wrapper metadata; root integrated rebuild is the current verification route.

### GaussianAnalysis
- Source SHA-256: `d3a2800555f89d2fa2f780d48b56418c75268f3820c7740403e8c3658184b013`
- Public declarations: `diagonal_gaussian_integral`, `orthonormal_gaussian_integral`, `matrix_spectral_quadratic`, `matrix_gaussian_integral`, `matrix_gaussian_integrable`, `matrix_gaussian_normalized`, `precision_inverse_apply`, `precision_complete_square`, `matrix_gaussian_source_integral`
- Earlier successful compilation predates per-command wrapper metadata; root integrated rebuild is the current verification route.

### GaussianMoments
- Source SHA-256: `29645ac32e1dd8fe64295517c34ff0c615ca2ef3c2090716479048ab681874a3`
- Public declarations: `integral_matrixGaussianWeight`, `matrix_gaussian_mgf`, `matrix_gaussian_integrableExpSet`, `matrix_gaussian_first_tilted_moment`, `matrix_gaussian_mean_zero`, `matrix_gaussian_second_moment`, `matrix_gaussian_normalized_second_moment`, `matrix_gaussian_projection_integrable`, `matrix_gaussian_cross_moment`, `matrix_gaussian_energy_integrable`, `matrix_gaussian_normalized_mean`, `matrix_gaussian_normalized_covariance`, `matrix_gaussian_maximum_entropy`
- Earlier successful compilation predates per-command wrapper metadata; root integrated rebuild is the current verification route.

### MatrixResolvent
- Source SHA-256: `d05229d8f6d4e4154ae6b0b05537247087bc787123fa6d92bcb9e9a9a574921a`
- Public declarations: `matrix_inverse_spectral`, `matrix_heat_spectral`, `matrix_heat_resolvent`
- Earlier successful compilation predates per-command wrapper metadata; root integrated rebuild is the current verification route.

### FieldCalculus
- Source SHA-256: `cb452ead3c071d2a705c3ae0730d7c4d7b5357e725a29a0f4d6963253a927d59`
- Public declarations: `polarWave_hasDerivAt`, `polarWave_deriv`, `polarWave_second_hasDerivAt`, `polarWave_second_deriv`, `polar_density_current_derivatives`, `schrodinger_residual_amplitude_phase`, `local_schrodinger_iff_madelung`
- Earlier successful compilation predates per-command wrapper metadata; root integrated rebuild is the current verification route.

### FisherVariation
- Source SHA-256: `0f8c3d56404f1915b58dd04124677b0f6e53e275d52a931654f63f38378822b5`
- Public declarations: `fisher_amplitude_identity`, `amplitudeFisher_perturbation`, `amplitudeFisher_hasDerivAt`, `amplitudeFisher_first_variation`
- Earlier successful compilation predates per-command wrapper metadata; root integrated rebuild is the current verification route.

### MultidimensionalFields
- Source SHA-256: `01b26fc9d67ca98d48f596fd69263ca0d8d61b5f02b28c26a9943054f0d3bf91`
- Public declarations: `polarField_coordinate_second`, `polarField_laplacian`, `finite_dimensional_madelung`, `coordinate_probability_current_derivative`, `finite_dimensional_density_continuity`
- Earlier successful compilation predates per-command wrapper metadata; root integrated rebuild is the current verification route.

### BoxVariation
- Source SHA-256: `760626d3619398d21b937cc5ab7431c27c87361fc42296ff66cfb2b41c93be3f`
- Public declarations: `continuous_partialD`, `box_partial_integral_zero`, `partialD_mul`, `box_integration_by_parts`
- Earlier successful compilation predates per-command wrapper metadata; root integrated rebuild is the current verification route.

### FisherFields
- Source SHA-256: `6694fad96f58539793d2016c9d81a52ebfdd0939fff9d2576620a708e05a4775`
- Public declarations: `partialD_add_const_mul`, `boxFisher_amplitude_identity`, `boxFisher_perturbation`, `boxFisher_hasDerivAt`, `boxFisher_first_variation`
- Latest recorded successful target: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T164308.529950Z-59995.json`

### ClassicalFields
- Source SHA-256: `bcdc72b5c4603d69890916ee1c59e71b5f494762871b74a3718fd6e739913a7b`
- Public declarations: `contDiff_partialD`, `partialD_second_fderiv`, `partialD_commute`, `partialD_add`, `partialD_sub`, `fieldStrength_antisymmetric`, `fieldStrength_contDiff`, `fieldStrength_gauge_invariant`, `fieldStrength_bianchi`
- Latest recorded successful target: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T164414.665545Z-60774.json`

### QuadraticVariation
- Source SHA-256: `6e6765f52873eb4d3ff372ba79e725c2dd17fe79af5c04ae0203da63ab470ac4`
- Public declarations: `integral_square_affine`, `integral_square_affine_hasDerivAt`, `quadraticFieldAction_hasDerivAt`
- Latest recorded successful target: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T164453.215833Z-61271.json`

### MaxwellEquations
- Source SHA-256: `b91f669e999296ac11cb1056f206a4ff90a9495086246a01f2deafaa1cc18219`
- Public declarations: `partialD_weighted_sum`, `maxwell_wave_decomposition`, `maxwell_lorenz_gauge`, `fieldStrength_add_const_mul`, `maxwellAction_first_variation_raw`, `maxwellAction_first_variation`
- Latest recorded successful target: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T164547.855302Z-62022.json`

### FieldStationarity
- Source SHA-256: `5c75a8d9a82daaf96b1691cbf43e31f489a1f9ddf0a344e3b3e8758277779369`
- Public declarations: `openBox_isOpen`, `openBox_subset_Icc`, `box_fundamental_lemma`, `maxwell_of_stationary`
- Latest recorded successful target: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T165448.375493Z-69582.json`

### KleinGordonWKB
- Source SHA-256: `e5bc102400186046cf9a326d5c5e7000a717afc924e9e9c6e0e2d07213f956fd`
- Public declarations: `kleinGordon_scaled_polar_identity`, `kleinGordon_wkb_limit`, `kleinGordon_eikonal_of_small_residual`
- Latest recorded successful target: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T165004.382353Z-65476.json`

### KleinGordonAction
- Source SHA-256: `c2e57f0cdc95851964b24e869d6b6c1354ebcdb1c44c360a266fa325535dfb98`
- Public declarations: `kleinGordonAction_first_variation`, `kleinGordon_of_stationary`
- Latest recorded successful target: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T170400.380994Z-77147.json`

### HeatEffectiveAction
- Source SHA-256: `778b0b2481c3bf3d59128cb14dcefd0ef0cf1e7fb4c55dd48e9c6534b7c33478`
- Public declarations: `regulatedHeatAction_expansion`, `heatAction_remainder_bound`
- Latest recorded successful target: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T165902.254242Z-72988.json`

### MetricVariation
- Source SHA-256: `b2c50ba8fed747d1bb6ec8bc98d307533091ce4140886d917b71f246693685f9`
- Public declarations: `matrix_det_hasDerivAt_rows`, `matrix_det_hasDerivAt`, `metric_volume_hasDerivAt`, `gaussian_logdet_hasDerivAt`, `inverse_metric_volume_hasDerivAt`
- Latest recorded successful target: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T165930.277571Z-73361.json`

### MetricInverse
- Source SHA-256: `1f63cd34c4e6bcd31219b6fff96c8d83f520c92e007b2b6c34d714a439730857`
- Public declarations: `matrix_updateRow_hasDerivAt`, `matrix_inv_differentiableAt`, `matrix_mul_hasDerivAt`, `matrix_inv_hasDerivAt`
- Latest recorded successful target: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T170524.343054Z-78289.json`

### PalatiniVariation
- Source SHA-256: `acaa4967c640908e691ff6e4070ca5246a755d5def4e288f13c4685a2db43496`
- Public declarations: `connectionRicci_hasDerivAt`, `ricci_variation_eq_covariant_divergence`
- Latest recorded successful target: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T170100.641347Z-74590.json`

### CoordinateBridge
- Source SHA-256: `d9600c8bfd7a63b8b7951fe02d42cc68e57b026df3557d14f469ead0dbbee742`
- Public declarations: `coordinateDeriv_eq_partialD`, `coordinateDeriv₂_eq_partialD₂`, `spatialLaplacian_eq_frechet_trace`
- Latest recorded successful target: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T170440.324353Z-77732.json`

### LeviCivitaConnection
- Source SHA-256: `d30355148eb65c46798bedc967ab32f36da8e609ad5b05de7e43b04e663d0639`
- Public declarations: `leviCivita_lowering`, `lowerChristoffel_symmetric`, `leviCivita_torsion_free`, `leviCivita_metric_compatible`, `lowerChristoffel_affine`, `leviCivita_metric_hasDerivAt`
- Latest recorded successful target: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T170631.358807Z-79241.json`
