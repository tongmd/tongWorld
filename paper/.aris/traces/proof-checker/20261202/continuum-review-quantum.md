# Independent review of continuous quantum formalization

Reviewer: continuum formalization agent, independent of these modules' author.
Date: 2026-12-02.
Method: full source and theorem-hypothesis inspection. Compilation is reported by the owning agent; this review does not claim a second independent compiler invocation.

## Decision

No blocking mathematical or scope defect in the reviewed statements. Accept the modules for their explicit scopes. They do not by themselves close unrestricted Osterwalder–Schrader reconstruction, unbounded spectral/domain theory, infinite-dimensional trace-class thermal states, or tensor-product realization of every contraction.

## SpectralDynamics

The reconstruction theorem uses the actual continuous functional-calculus logarithm and Banach-algebra exponential. Positivity and invertibility imply a strictly positive real spectrum. The inverse exponential and integer-power identities are then proved, with nonzero time step. Nonnegative generator additionally requires a positive time step and a contraction. Finite injectivity is genuinely converted to invertibility; invertibility is not silently substituted for injectivity in the infinite-dimensional case.

The unitary evolution and Hilbert-vector derivative statements use bounded operators, and norm preservation additionally uses self-adjointness. The derivative formula alone does not require self-adjointness, which is mathematically correct. A totalized `CFC.log` exists on arbitrary inputs, but its recovery theorem has the necessary positivity/invertibility conditions. The file header accurately excludes injective operators with spectrum accumulating at zero, whose logarithm can be unbounded.

## ThermalOperator

The finite partition function is constructed from an actual energy eigenbasis and proved equal to the operator-exponential trace. Nontriviality ensures strictly positive partition and permits trace-one normalization. Positivity, invertibility, and the exact normalization term in minus-log density are all proved. Arbitrary real inverse temperature is valid in this finite-dimensional theorem. No trace-class result for an infinite-dimensional Gibbs operator follows from this module.

The name modular identity is legitimate for the finite density's modular Hamiltonian; this is not a separate proof of Tomita–Takesaki modular automorphisms in general von Neumann algebras.

## HilbertReconstruction

The input is an arbitrary positive semidefinite sesquilinear core. The output is explicitly the separation/null quotient followed by uniform completion, with induced complex Hilbert structure. Inner-product preservation, null-vector equivalence, dense image, and equality modulo null differences are genuine properties of this construction. No finite-dimensional surrogate is used.

The input form's reflection positivity, translation compatibility, Euclidean consistency/regularity axioms, and unbounded Hamiltonian reconstruction are separate obligations. The module states this boundary explicitly; it should not be reported as the complete OS theorem.

## ContinuousRelationalTime

The conditional-state derivative follows from the real-linear derivative of a bounded conjugate-linear contraction and the stationary intertwining relation. The conjugation sign is essential and is handled in the proof. The assumed clock equation is about the independently supplied clock trajectory, not the desired system equation. The bounded-clock corollary constructs this trajectory using the actual operator exponential.

Review finding fixed by the author: the initial header's reference to a stated Hamiltonian domain could suggest arbitrary densely defined unbounded operators. The corrected header now says HC and HS are linear maps on their entire carrier spaces, and explicitly retains domain embeddings, invariance, and trajectory-domain checks for genuinely unbounded operators. The theorem also does not construct a joint tensor-product vector for every bounded conjugate-linear Q; the header only says Hilbert–Schmidt contractions are included.

## Reviewed source hashes

- `TongWorld/SpectralDynamics.lean`: `a647bbd710dd3c7d68ab425436a293eedf2afbe671022beee4f3862c970d68ee`
- `TongWorld/ThermalOperator.lean`: `60fc920c1e1534b4406c27408b6422a0235e99971fbbc0fd37335bcf32491321`
- `TongWorld/HilbertReconstruction.lean`: `ec61fe457ff5cfe4f4b05145c528039cb1b9d5756da5a9523c98901de841e028`
- `TongWorld/ContinuousRelationalTime.lean`: `d82464608fe623b3fa60c8b6860404be3ccdee377b6b5f903580264c58b785ea`
