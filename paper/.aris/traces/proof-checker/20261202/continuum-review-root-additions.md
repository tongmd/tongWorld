# Independent review of root proof additions — 2026-12-02

Reviewer: continuum agent. Method: full source/statement/dependency reading; successful kernel builds reported by the author, not independently rerun in this review.

## Decision

PASS for the exact theorem statements. No conclusion-as-hypothesis or mathematical defect found. Two scope boundaries need preservation when reporting the combined claims.

## NonrelativisticEnergy

The energy is the actual square root sqrt(m²c⁴+c²p²). The proof derives an exact rationalization and a global sixth-order remainder bound from s=sqrt(1+u), with u≥0. Both inequalities and the norm-based IsBigO conclusion are mathematically correct. Positive m and c are explicit; the theorem concerns a massive particle and a scalar momentum magnitude/signed scalar coordinate. It does not claim a massless expansion. The stronger global error bound supports the local O(p⁶) expansion without any unproved Taylor remainder assumption.

## RandomAccessProtocol

The recursive Tree, message, selected leaf, path errors and decoder are actual finite recursive functions. The induction proves decoding equals the selected bit XOR the path parity, including depth zero. The product error weights are normalized for all real E, and nonnegative for |E|≤1, which is exactly the domain needed to interpret the sum as a probability. The parity success law is an actual sum over the even-parity event.

The deterministic protocol and the product noise law are proved separately. The source does not yet construct a random assignment of all internal-node errors and prove that `errors tree path` has the specified product law, nor does it directly sum protocol correctness over a randomized tree. Therefore the combined (1+E^n)/2 protocol-success statement is conditional on independent isotropic errors along the chosen path. That is a legitimate model assumption, but its connection to a full-tree probability construction should not be reported as an already checked theorem. The formal decoder represents the box correlation algebra; no operational no-signaling realization is asserted by these declarations.

## SpinorAction

The congruence composition and real-linearity identities are valid. For det A=1, trivial action on all Hermitian matrices first implies unitarity (test X=I), then commutation with the Hermitian basis tests. This forces a scalar matrix, and det A=1 restricts the scalar to ±1. The converse is proved directly. The diagonal SL(2,C) subgroup is shown to have determinant one and to act by the actual z-direction Lorentz boost on Pauli coordinates, preserving x and y.

The exact kernel result plus a boost family does not prove surjectivity of the action onto the proper orthochronous Lorentz group. Any manuscript claim of the full double-cover theorem still requires that separate image/surjectivity result (unless supplied elsewhere).

## Source hashes
- `NonrelativisticEnergy.lean`: `fe91a925c8749a584f8b68d5672482172440d5170616421e95743deca47fc98f`
- `RandomAccessProtocol.lean`: `5478cc4a027f4cd8099b50f14a85239ac4e32973b9d47913b24efd61bca961aa`
- `SpinorAction.lean`: `fc4370e66832de694d09b515e74a1370466544979e6925dd4814aa9c765c2afc`
