# Selection on independent signs

[Overview paper, §§3–5](../paper/SharedLaws.pdf) · [Project home](../README.md)

Take the ordered answers to distinct queries as the reference sample. Each answer is a fresh fair sign. A word encodes minus signs by `true`, and `errors` counts them. A selector assigns a probability of acceptance in $[0,1]$ to each complete word. This permits randomized decisions at ties.

## What is formalized

**Theorem 1.** [Transcript](Transcript.lean) counts words, proves the binomial envelope for accepted submasses and groups arbitrary statistics of the count. [Finite](Finite.lean) averages over the unread signs, constructs a threshold at every mass in $(0,1]$ and proves optimality. [fixed_acceptance](Transcript.lean#L164) realizes it as a decision on words. The objective is the unnormalized accepted second moment. Subtract $kp$ and divide by $pN(N-1)$ to obtain the reported mean product.

**Corollary 2.** [Types](Types.lean) proves the two type bounds using the mode at the empirical parameter. [Rate](Rate.lean) picks a count whose squared bias is at least the conditional mean minus $1/(k+1)$ and whose reference mass is at least $p/(k+1)^2$. The logarithmic penalty vanishes. The statement of [sharp_converse](Rate.lean#L102) uses eventual lower bounds for every strict minorant, so it covers infinite limiting loss. The Lean cost at error fraction $d$ is $\log 2-H(d)=I(1-2d)$, where $H$ is binary entropy. [sharp_example](Sharp.lean#L82) uses the two reflected counts with half acceptance on each. This constant factor changes the finite acceptance probability and leaves the rate unchanged. [parameters](Transcript.lean#L176) supplies a distortion for every feasible positive limit.

**Proposition 3.** [acceptance](Transcript.lean#L68) counts the union of the two disjoint balls under the uniform word measure. [Ball](Ball.lean) bounds the exponent and the shortfall in errors relative to the outermost shell. [OneBit](OneBit.lean) divides completion counts by the size of a ball and proves a recursion for every fixed word. The orientation average converges in [total variation](OneBit.lean#L124) and the [pair product](OneBit.lean#L136) tends to $(1-2d)^2$. The arguments include $d=0$.

## Where the probabilistic interpretation enters

Section 3 justifies replacing an adaptive procedure with its ordered stream of answers by deferred decisions, including padding an early stop. The code starts with that stream. It does not implement site-addressed algorithms or a probability space of random seeds. The identity for a uniformly drawn pair is the expansion of the squared sum in Eq. (1). Section 5 uses sign symmetry to assign equal weights to the two orientations and exchangeability to identify any fixed distinct sites with a prefix. These reductions are given in the paper. The formal limits concern the resulting explicit finite distributions.

## Reproduce

From the repository root with Lean and mathlib 4.19.0, run

```sh
lake exe cache get
make selection
```

The [check script](../scripts/check-selection.sh) compiles seven source modules with warnings treated as errors. It checks the dependencies of the 11 declarations listed in [Audit.lean](Audit.lean) against the standard Lean axioms and writes `build/selection/axioms.log`. This check is separate from the earlier [companion library audit](../docs/verification/current-build.json).
