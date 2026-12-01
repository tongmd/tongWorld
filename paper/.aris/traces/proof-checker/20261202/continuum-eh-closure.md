# Einstein–Hilbert closure checkpoint

All listed modules compiled in the isolated pinned Lean4.19/mathlib4.19 secondary workspace; EinsteinHilbertVariation clean dependency rebuild appears in EinsteinHilbertTests target log. Parent owns integrated primary build and all-declaration axiom audit.

The actual action first variation, compact-test realization, pointwise vacuum Einstein equation and sourced equation with coefficient 8πG/c⁴ are compiled. This supersedes remaining items 2–5 in the earlier continuum-mathematics-checkpoint.md.

Exact scope: Coordinate-box interior in arbitrary finite dimension≥1, C3 globally defined symmetric inverse metrics with fixed determinant sign, arbitrary compact symmetric test tangents realized by derived nondegenerate smooth curves. Matter stress tensor specified by actual matter-action variation.

Remaining scope:

- The curved small-time heat-trace coefficient theorem supplying volume+scalar-curvature/6 remains an explicit imported mathematical result. Its regulated integral consequences and remainder bound are proved.
- Global manifold gluing and boundary actions for noncompact/boundary-nonzero variations are outside these local compact-support statements.
- The full two-field Fisher action chain is now owned by time_geometry.

## MatrixFieldCalculus

- Source: `TongWorld/MatrixFieldCalculus.lean`
- SHA-256: `dee2670d0b3bc2161cfd3ee1aeb9cf830c135d5ba2b5a7ab54a2f7c3aac810b2`
- Public theorems: `matrix_field_coordinate_hasDerivAt`, `matrix_det_field_contDiff`, `matrix_inv_field_contDiff`, `matrixPartial_inv`, `metric_volume_coordinate_derivative`
- Successful target log: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T171334.574113Z-85175.json`

## MetricCompatibility

- Source: `TongWorld/MetricCompatibility.lean`
- SHA-256: `17fbbe411c85290ca9b2f1cebd247f83316815582d4599b4d7421382d2de8c9b`
- Public theorems: `metric_compatible_matrix`, `inverse_metric_compatible_matrix`, `metric_volume_contDiff`, `metric_volume_partialD`, `metric_volume_connection_trace`, `metric_weighted_divergence`
- Successful target log: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T171604.454994Z-87191.json`

## TensorContractions

- Source: `TongWorld/TensorContractions.lean`
- SHA-256: `9a41a17feffa5072e89ae153f353f7be100afdeb167984401f7fa26458814935`
- Public theorems: `partialD_sum`, `covariant_connection_trace`, `covariant_raise_covector`, `covariant_contract_connection_tensor`, `covariantVectorDerivative_sub`, `contractedRicci_covariantDivergence`
- Successful target log: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T172057.316017Z-91060.json`

## PalatiniDivergence

- Source: `TongWorld/PalatiniDivergence.lean`
- SHA-256: `ccdb4e4df69b75c287f8e0b8e3147b5b6368e01e97f10da2259862702edf4433`
- Public theorems: `inverse_metric_component_compatible`, `inverse_metric_symmetric`, `palatiniVector_contDiff`, `contracted_palatini_volume_divergence`, `contracted_palatini_integral_zero`
- Successful target log: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T172256.282113Z-92623.json`

## KleinGordonRestPhase

- Source: `TongWorld/KleinGordonRestPhase.lean`
- SHA-256: `c39a725084c340b039ded72cd817cb89c051319deb0b1c81b6a3dfb5c66264cf`
- Public theorems: `complexExponentialPhase_second_deriv`, `spatialLaplacian_const_mul`, `kleinGordon_rest_phase_identity`
- Successful target log: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T172456.409233Z-94191.json`

## MetricAdmissibility

- Source: `TongWorld/MetricAdmissibility.lean`
- SHA-256: `40a16501c7b72e7fdf61c91ee1127125a8d57208a6f2b48635e28d7e1874941e`
- Public theorems: `compact_metric_perturbation_strip`, `saturatedParameter_zero`, `saturatedParameter_bound`, `saturatedParameter_hasDerivAt`, `saturatedParameter_contDiff`, `compact_metric_admissible_curve`, `saturatedMetric_contDiff`
- Successful target log: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T173407.219770Z-1472.json`

## JointFieldCalculus

- Source: `TongWorld/JointFieldCalculus.lean`
- SHA-256: `bd1ef09bdb6ed8f8295d7eb184cf90c0baabc48557f2023bb71c54e134fa5ab9`
- Public theorems: `partialD_slice_eq_joint`, `parameterD_eq_joint`, `joint_partialD_contDiff`, `joint_parameterD_contDiff`, `parameterD_partialD_commute`, `parameterD_hasDerivAt`, `parameterD_partialD_hasDerivAt`
- Successful target log: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T173553.322844Z-2890.json`

## MetricFamilies

- Source: `TongWorld/MetricFamilies.lean`
- SHA-256: `997b4e079c2a8d516dc9fb7fe86b6316b4a2302dff46943ff41a256bb2d62c47`
- Public theorems: `joint_lowerChristoffel_contDiff`, `joint_leviCivita_contDiff`, `connectionParameterD_contDiff`, `connectionParameterD_symmetric`, `connectionRicci_family_hasDerivAt`, `metricRicci_family_hasDerivAt`
- Successful target log: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T173624.711565Z-3343.json`

## BoxParameterIntegral

- Source: `TongWorld/BoxParameterIntegral.lean`
- SHA-256: `efed5ad381476e2d9c28796e12f6158db85cfee12fa645b9866bdadc9e525fa8`
- Public theorems: `box_parameter_integral_hasDerivAt`
- Successful target log: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T173810.601958Z-4867.json`

## MetricGerms

- Source: `TongWorld/MetricGerms.lean`
- SHA-256: `249a6f413a8bb3b0bb2ab10f9cbdfb81bee366bf374cb4572520556f84ba20b0`
- Public theorems: `leviCivita_congr_germ`, `saturatedMetric_germ_outside_support`, `inverse_saturatedMetric_germ_outside_support`, `saturated_connectionParameterD_zero`
- Successful target log: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T174313.034124Z-7658.json`

## RicciSymmetry

- Source: `TongWorld/RicciSymmetry.lean`
- SHA-256: `628345f0ee6c6c6b3f14d0d7934d33f92505223c94d52f0f2a99630f412241cc`
- Public theorems: `connectionRicci_antisymmetric`, `metric_volume_contDiff_order`, `metric_logvolume_partialD`, `metricRicci_symmetric`
- Successful target log: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T174801.066261Z-10361.json`

## EinsteinHilbertVariation

- Source: `TongWorld/EinsteinHilbertVariation.lean`
- SHA-256: `c02252fff2b40920e2247ecfa647dc04d4f60e77572b9a56e478f9b1ecc9f691`
- Public theorems: `joint_connectionRicci_contDiff`, `joint_einsteinHilbertDensity_contDiff`, `einsteinHilbertDensity_family_hasDerivAt`, `ricciLinearVariation_continuous`, `einsteinHilbertAction_family_hasDerivAt`
- Successful target log: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T175114.188543Z-12454.json`

## SymmetricTensorTests

- Source: `TongWorld/SymmetricTensorTests.lean`
- SHA-256: `06deb92ad959d1d73d262bbecda0602bc549de11ae1c2a1ad2af4692a6fa224e`
- Public theorems: `symmetric_tensor_box_fundamental_lemma`
- Successful target log: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T175239.427223Z-13677.json`

## EinsteinHilbertTests

- Source: `TongWorld/EinsteinHilbertTests.lean`
- SHA-256: `cf0ab2623817698dc9f1c9b7b9f88a2b507a2a07e1f4e082731304c8bb67b3e8`
- Public theorems: `symmetric_trace_contraction`, `einstein_contraction_identity`, `saturatedMetric_parameterD`, `einsteinHilbertAction_compact_variation`, `einsteinTensor_continuous`, `einsteinTensor_symmetric`, `einstein_of_stationary`
- Successful target log: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T175500.594495Z-15058.json`

## EinsteinMatter

- Source: `TongWorld/EinsteinMatter.lean`
- SHA-256: `6604a7e827c59f953af4145710e5e96232803bd0ca18f7ccbd40d3f1d44aeaf6`
- Public theorems: `einstein_with_matter_of_stationary`
- Successful target log: `/Users/stone/output/tongworld-full-lean-20261201/compiler-logs/20261201T175622.263637Z-16067.json`

