# Independent actual-source review: machine and dispersion constructions

Reviewer: `/root/tongworld_time_geometry`. Actual sources read in full, with compiler success reported by the parent separately.

DescriptionMachines: PASS for the formal statements. The one-bit distinguished output is an actual partial interpreter, empty and unsupported false-prefixed programs stay undefined, and the prefix-free proof uses actual halting domains. Partial recursiveness is established by an actual primitive-recursive decoder and Partrec composition/bind. The compiler theorem preserves every supplied computable bounded-overhead simulation compiler and adds exactly one bit. It does not replace nontermination by an arbitrary total output. The finite-domain computability statement is appropriately conditional on Primcodable types.

Scope note M01: `finite_rational_sampling_table` constructs the sampling law from supplied nonnegative integer multiplicities. `finite_rational_sampling_normalized` separately enforces positive total multiplicity. This covers every rational law once a common-denominator representation is supplied, but this file does not itself prove the representation lemma for an arbitrary rational-valued probability vector. The displayed theorem is correct, including its algebraic empty-seed case; a claim that the arbitrary-rational representation step is kernel-checked would require an additional bridge.

LatticeDispersion: PASS for the formal statements. The exact nearest-neighbor eigenvalue follows from the actual exponential Bloch function and the defined difference operator. The quadratic low-momentum limit is a genuine punctured-neighborhood limit, derived from the sine derivative and the cosine half-angle identity; the zero slope is an actual derivative. The source correctly calls these generalized modes rather than normalized ℓ² eigenvectors. These results establish a local nonrelativistic dispersion example; they do not alone instantiate the bounded self-adjoint operator and its unitary flow on ℓ².

Source SHA-256 values:
- `TongWorld/DescriptionMachines.lean`: `72df1f4a51e889e03d358c24c634581b3590619a035c73fb8fed266f9ee1cc31`
- `TongWorld/LatticeDispersion.lean`: `7f877a5bb7306e3fdb5b7fccb81b60263d31f81bf66004ea538291e7b73ccfb1`


## M01 closeout

Status: CLOSED after reading the final actual source and the parent-reported successful pinned build. DescriptionMachines SHA-256: `a7aa7294b18dbf94abd9bcb778599190a28551f088dd32324ab95ab2826e38fb`.

`rational_law_integer_counts` starts from an arbitrary finite nonnegative normalized rational vector. It constructs the positive common denominator as the product of all denominators and each natural count as the nonnegative numerator times the other denominators. The proof establishes each count equals the corresponding rational weight times the common denominator, then derives that the counts sum to that denominator. Thus neither integer representability nor nonempty seed mass is assumed. `every_rational_law_has_sampling_table` composes this construction with the actual sigma-type uniform seed projection and transports the exact rational equality to real probabilities. The prior missing rational-vector-to-counts bridge is now present. No new mathematical defect found.


## Boolean circuit extension

Status: PASS actual-source review, parent-reported pinned build passed. BooleanCircuits SHA-256: `0d0fe2d0ba54f725358fa11bc331529fc33d3c5a5752ca46e31fb49ab02d3cf5`.

The circuit datatype has actual input, constant, AND, OR and NOT constructors, with an independently defined recursive evaluator. The construction forms each truth-table row as a finite conjunction of literals, proves this row evaluates to true exactly on the indicated input, then disjoins precisely the rows where the target function is true. The final equality is of circuit evaluation and the requested Boolean function. The empty input set is covered by the true empty conjunction. Multiple output coordinates are handled by separate finite circuits. No computational-efficiency claim is made, and the arbitrary finite input type is enumerated classically. There is no hidden assumption of circuit representability.
