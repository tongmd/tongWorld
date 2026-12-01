# Independent source review: unbounded transfer and spectral domains

Reviewer: `/root/tongworld_time_geometry`. Read the actual eight source files, including the complete bounded spectral construction and its dense-isometry extension. This is semantic source review; compiler/axiom evidence is tracked separately.

PASS: the multiplication-form spectral theorem is constructed, not assumed as a representation field. Positive scalar functionals are represented by finite regular measures via mathlib Riesz–Markov. Norm equality identifies each cyclic space with an L² space; the noninjective dense map is correctly quotiented by its kernel before continuous extension. Zorn maximality and the orthogonal-complement argument establish totality. Disjoint-fiber measure embeddings are proved isometric, orthogonal, and total, including potentially uncountable index sets. The final spectral coordinate belongs to the actual real spectrum. No separability or hidden sigma-finiteness premise is inserted.

PASS: `energyDomain` is exactly {f∈L² : hf∈L²}, and `energyOperator` is an actual LinearPMap on that submodule. The ±i resolvents are explicit multiplication by (h±i)^(-1). Their norm bounds put the inverse and its h-product in L², so surjectivity is a conclusion. The abstract symmetric-resolvent theorem first derives dense domain from the orthogonal complement, then proves equality with mathlib's partial adjoint. Self-adjointness is not a hypothesis smuggled into the energy construction.

PASS: for every real measurable energy, the phase multipliers define actual L² linear isometries; opposite time proves surjectivity, so they are unitary equivalences. The group law is equality of L² operators, not only scalar phases. Strong continuity uses the genuine integrable dominating function 4|f|². The strong derivative on the maximal multiplication domain uses 4|hf|² and dominated convergence for difference quotients. Domain preservation and commutation are then proved and yield the derivative at every time. The theorem proves differentiability for every vector in that domain; an independent converse characterization from existence of a strong derivative is not stated.

PASS: physical transport uses the precise pullback domain H.domain.comap U, not a totalized unbounded map. Formal symmetry and both resolvent surjections are transported by the unitary, giving actual self-adjointness on the original Hilbert space.

PASS: `injective_positive_transfer_unbounded_log` assumes positivity, injectivity, and contractivity, with no bounded inverse or positive spectral lower bound. Spectrum membership gives 0≤φ≤1. Because zero may remain in the spectrum, the proof separately shows every L² vector vanishes almost everywhere on {φ=0}; it does not incorrectly infer that this set has zero measure in a possibly non-sigma-finite representation. The totalized value log(0)=0 is therefore harmless on the represented Hilbert space. The scalar exponential recovers φ where φ>0, and vectorwise vanishing handles φ=0. Measurable logarithmic energy can be unbounded; its self-adjoint multiplication operator is transported back to the original space.

Q01 (scope bridge, pending): the reviewed `UnboundedTransfer` statement returns original-space self-adjoint H, actual spectral heat recovery on every vector, and strong continuity of pulled-back dynamics. The all-time strong Schrödinger derivative is presently explicit in spectral L² in `EnergyGeneratorDerivative`; the agent is adding `UnboundedDynamics` to state and prove the original-space unitary/domain/derivative/heat-operator chain together. This does not invalidate any reviewed theorem. Close Q01 only after reviewing the actual final bridge source and successful compiler result.

Source SHA-256 values:
- `TongWorld/BoundedSpectralMeasure.lean`: `38bb8a698f59c3670a3f867fbbbaaaf57e639b3e33d0c1d8a3903fbc34baf19d`
- `TongWorld/DenseIsometryExtension.lean`: `714e2bb892a7c9ff4203fdfbb9c9ddbb448cb43e3950a2ec44be85d8d4cc32b9`
- `TongWorld/UnboundedSpectralDomains.lean`: `4d00f72161361451c766fe1584fa662c7f8aff493bf3371cec3275bde9405c3c`
- `TongWorld/UnboundedMultiplication.lean`: `64176cd56bc84631bd849e50b2108e28c488b6eacbbc9765cb22a4f336bfc1a1`
- `TongWorld/MultiplicationDynamics.lean`: `9fdcedae2fcb81b5b1d44f8f347f15beef164b12e98b5c7c2a03acc4727a7b87`
- `TongWorld/EnergyGeneratorDerivative.lean`: `202e4e16e4e52af54a58fb14f788f80f06862366534ecb905fb7260a7f595ccb`
- `TongWorld/PartialOperatorTransport.lean`: `c99e3bce70d96eb1865ee470c75aec27c7b4892d9266f856ad9e23ea235a75a6`
- `TongWorld/UnboundedTransfer.lean`: `e2bcc6b64a09d14ebcbb1c8d5d9df4282f5998c46eaffae1f1cc30aad5c04be8`


## Q01 closeout

Status: CLOSED. The final actual UnboundedDynamics source was independently read, and its successful pinned Lean build was reported by its author. SHA-256: `e94e687dc9fca2e2ddd52a68d18f4dcb87fe1b1a512054f7e9c0a666922fd141`. All eight previously reviewed core source hashes are unchanged.

The original-space wrapper constructs the actual unitary isometry equivalences, proves the group law and strong continuity, proves preservation of the transported maximal Hamiltonian domain, and transports the all-time strong derivative as exactly minus i times that Hamiltonian. The final no-gap transfer theorem additionally supplies actual self-adjointness, nonnegative quadratic form, and equality of the given transfer with the bounded heat operator at the positive step. Heat identity, semigroup, integer-power law and norm contraction are separately proved on the original Hilbert space. Thus the previously missing final connection of the original transfer space, domain and generator derivative is now checked. No spectral gap, bounded inverse, eigenbasis, assumed self-adjointness conclusion, or assumed evolution equation has been inserted. The explicit positivity-proof argument repair in the semigroup rewrite changes elaboration only.
