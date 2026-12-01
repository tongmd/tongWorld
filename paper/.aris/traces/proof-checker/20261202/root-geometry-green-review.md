# Independent source review of geometric volume and Green asymptotics

Reviewer: root, independently of author /root/tongworld_time_geometry.
Scope: actual definitions, full proof bodies and the stated hypotheses in the five hashed sources below. This is a semantic source review; the separate compiler and kernel reports certify elaboration and axiom closure.

Verdict: PASS for the exact declared scopes.

The boost is constructed by splitting a unit spatial axis and its orthogonal kernel. Its determinant is proved by conjugacy, so its actual Haar-measure preservation does not assume a Lorentz Jacobian. Minkowski-square and future-cone preservation are proved separately. The rest-frame construction handles a zero spatial displacement directly, and otherwise normalizes its actual norm. General diamond translation is an actual measure-preserving translation. Timelike endpoints use the constructed boost; null/coincident endpoints are contained in a measurable time graph with zero volume by Fubini. The stated formula assumes positive spatial dimension and future-causal endpoint order.

The Bessel object is an actual Lebesgue integral. A Gaussian majorant establishes integrability before comparisons and changes of variables. The lower bound integrates over (0,1/sqrt(z)] and uses cosh(nu*t)>=1, so it does not rely on a sign restriction on nu. The upper constant depends on nu but not z>=1. The logarithmic result follows from positive lower bounds and monotonicity of log. It is a bounded logarithmic remainder, not the stronger asymptotic equivalence with the sharp Bessel prefactor.

The heat substitution s=c*exp(t) is differentiable and injective onto the positive half-line. Its absolute Jacobian and actual transformed integrability are supplied to mathlib's integral theorem. The physical Green normalization is retained; the logarithmic coefficient changes to (d-1)/2 after the r-dependent power is included. The remainder constant is independent of radius for fixed d,D,mu. D>0,mu>0 and r>0 are explicit; the statement does not extend to zero killing, coincident-point singularities, or simultaneous regulator limits.

Boundary checks: zero spatial displacement; null/coincident endpoints; positive spatial dimension; arbitrary real Bessel order; z=1; fixed positive diffusion/killing parameters; no assumed saddle-equals-integral step. No circular dependency or conclusion-as-premise found.
