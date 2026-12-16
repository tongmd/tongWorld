# TongWorld

[![Verify TongWorld](https://github.com/tongmd/tongWorld/actions/workflows/build.yml/badge.svg)](https://github.com/tongmd/tongWorld/actions/workflows/build.yml)

[Interactive explorer](https://world.stonezhang.com/) · [Observer test](https://world.stonezhang.com/#tab-observer) · [Research notes](docs/RESEARCH_NOTES.md) · [Build record](docs/verification/current-build.json)

When does a pattern in one record help predict the next? TongWorld studies how finite observers, tasks and selection rules shape what we infer about a world. The four manuscripts cover categorical and continuous measurements, dependency order, statistical mechanics and geometric reconstruction.

## Start with the proofs

Eight self-contained notes give mathematical arguments and the Lean declarations behind each step. The longer manuscripts below also discuss open problems, numerical evidence and arguments outside the formal library.

| Question | Proof note | Lean entry point |
|---|---|---|
| Can denominator tests recover a finite abelian group? | [Denominator Exponents for Finite Abelian Addition under Divisible Errors](paper/verified/RecordDenominators.pdf) · [TeX](paper/verified/RecordDenominators.tex) | [Addition](TongWorld/AdditionRecords.lean) · [Endpoint rules](TongWorld/RecordDenominators.lean) · [Gcd](TongWorld/RecordGCD.lean) · [All residues](TongWorld/TorsionExponent.lean) · [Reconstruction](TongWorld/GridDecision.lean) · [Two labels](TongWorld/BinaryEvenLeading.lean) |
| How much does a sum of real products save on an addition table? | [Arithmetic Approximation of Addition Tensors at Prescribed CP Rank](paper/verified/RankBudgets.pdf) · [TeX](paper/verified/RankBudgets.tex) | [All cyclic ranks](TongWorld/WindowAll.lean) · [Finite test](TongWorld/WindowSearch.lean) · [Prescribed classes](TongWorld/ResidueClass.lean) · [Unit denominators](TongWorld/BlockGap.lean) · [Fixed rank](TongWorld/AxesClasses.lean) · [Partial valuations](TongWorld/SeedClass.lean) · [Rounded formula](TongWorld/SplitLevel.lean) · [Seven labels in a class](TongWorld/TriSeven.lean) · [Eight labels](TongWorld/FourEight.lean) · [Abelian factors](TongWorld/BlockRank.lean) · [Odd primes](TongWorld/ResiduePower.lean) · [Prime orders](TongWorld/WindowReturns.lean) · [Divisor ranks](TongWorld/MultiExponent.lean) · [High ranks](TongWorld/DeficitExponent.lean) · [Five labels](TongWorld/FiveExponent.lean) · [Prime cycles](TongWorld/PrimeSlices.lean) · [Two products](TongWorld/OddExponent.lean) · [Seven labels](TongWorld/SevenExponent.lean) · [Endpoint rules](TongWorld/MultiRecords.lean) |
| How much can the denominator grow when every bipartition is constrained? | [Exact Denominators for Simultaneous Tensor Cuts under Divisible Errors](paper/verified/ExactDenominators.pdf) · [TeX](paper/verified/ExactDenominators.tex) | [Unbounded ratio](TongWorld/HighPrecision.lean) · [Example](TongWorld/CoordinateGap.lean) · [Prime powers](TongWorld/PowerProfile.lean) · [Integer algorithm](TongWorld/RationalMinimum.lean) |
| How much precision does cyclic addition need? When can one approximation meet every cut budget? | [Denominator Costs for Cyclic Addition and Low-Rank Cuts under Divisible Errors](paper/verified/ArithmeticMerge.pdf) · [TeX](paper/verified/ArithmeticMerge.tex) | [Minimum denominator](TongWorld/CyclicTolerance.lean) · [Worst case](TongWorld/UniversalPrecision.lean) · [Exact leading term](TongWorld/CutAsymptotics.lean) · [Growing cuts](TongWorld/CutSublinear.lean) · [All cuts](TongWorld/TensorShared.lean) · [Exact rounding](TongWorld/DoubleEnergy.lean) · [Optimal threshold](TongWorld/SharpRounding.lean) · [Examples](TongWorld/RoundingExamples.lean) |
| When do sparse graph pressures agree? How many competing harmonics can the first mode withstand? | [Sparse Graph Pressure and Harmonic Selection on the Circle](paper/verified/SparsePressure.pdf) · [TeX](paper/verified/SparsePressure.tex) | [Annealed comparison](TongWorld/SparseMatched.lean) · [Quenched limits](TongWorld/SparsePressure.lean) · [Subgraph bound](TongWorld/SparseArc.lean) · [Harmonic cutoff](TongWorld/SharpCutoff.lean) |
| How many three-vertex cycles survive as components, and where do they occur? | [A Poisson Window for Three-Vertex Components in Labelled Tournaments](paper/verified/TournamentWindow.pdf) · [TeX](paper/verified/TournamentWindow.tex) | [Actual trimer count](TongWorld/TournamentTV.lean) · [Locations](TongWorld/IntervalProbabilities.lean) · [Calibration drift](TongWorld/BurnsideDrift.lean) |
| When do repeated endpoint tests select a common local lattice at every state? | [Local Lattice Geometry from Repeated Endpoint Tests](paper/verified/RecordGeometry.pdf) · [TeX](paper/verified/RecordGeometry.tex) | [Walk protocol](TongWorld/WalkProtocol.lean) · [Short relations](TongWorld/ShortRelations.lean) · [Posterior geometry](TongWorld/SelectedGeometry.lean) |
| What does a good fit on one of many overlapping arrays imply for a fresh array? | [Selection by Optimal Prediction on Overlapping Arrays](paper/verified/ObserverSelection.pdf) · [TeX](paper/verified/ObserverSelection.tex) | [Population limit and selection](TongWorld/ObserverPopulationSelection.lean) · [Noise floor](TongWorld/ObserverNoiseFloor.lean) |

[Proof dependencies, assumptions and remaining questions](docs/RESEARCH_NOTES.md#proof-map) · [All public declarations](docs/theorem-inventory.json)

## Arithmetic tensor geometry

### The cost of merging two endpoint records

Two elements of a group act on the same starting point. A decoder sees their endpoints and must predict the endpoint of their composition in either order. If every record is reachable and the rule is exact, [the records form an abelian group](TongWorld/AbelianRecords.lean) under this rule. Different operations may give the same record.

Fix the group of $N\ge2$ records and $m\ge2$. Approximate the whole addition table $T_{ijk}=\mathbf 1_{i+j=k}$ by one product $Z_{ijk}=a_i b_j c_k$ with $dZ$ integral. Allow $T=Z+mG+E$ with arbitrary integral $G$ and $\lVert E\rVert_F\le N\epsilon$. The [least denominator](TongWorld/AdditionRecords.lean) as $\epsilon\to0^+$ has the following orders.

| Denominators | $\gcd(N,m)=1$ | $\gcd(N,m)>1$ |
|---|---|---|
| All positive integers | $\Theta(\epsilon^{1-N})$ | $\Theta(\epsilon^{1-N})$ |
| Coprime to $m$ | $\Theta(\epsilon^{1-N})$ | $\Theta(\epsilon^{-N})$ |

Write $D$ for the unrestricted minimum. The [gcd identity](TongWorld/RecordGCD.lean) holds for all sufficiently small positive tolerances,

$$\gcd(D,m)=\gcd(N,m).$$

In fact, every feasible $d$ with $d(\sqrt N\epsilon)^N<1$ is divisible by $\gcd(N,m)$. The [proof](paper/verified/RecordDenominators.pdf) uses primitive integer relations on the rows of two flattenings of the same residual. The upper bound uses an adjugate column of an integral group matrix.

### Every residue class

Fix any period $L\ge1$ and require $d\equiv r\pmod L$. The condition applies to a grid clearing the product, so every positive multiple of a feasible denominator is allowed. Write $\tau_m$ for the [number of records killed by multiplication by $m$](TongWorld/TorsionSize.lean). For cyclic factors of orders $n_j$ this is $\prod_j\gcd(n_j,m)$. The [least denominator in the class](TongWorld/TorsionExponent.lean) satisfies

$$D_{L,r}(\epsilon)=\begin{cases}
\Theta(\epsilon^{1-N}) & \gcd(\tau_m,L)\mid r,\\
\Theta(\epsilon^{-N}) & \gcd(\tau_m,L)\nmid r.
\end{cases}$$

Every feasible grid satisfying $2d(N^2\epsilon)^N<1$ is [divisible by $\tau_m$](TongWorld/TorsionObstruction.lean). The [matching construction](TongWorld/TorsionUpper.lean) changes one row of each cyclic shift and gives $d=\tau_m q$ with $\gcd(q,L)=1$ and bounded $d\epsilon^{N-1}$. Multiplying this grid by at most $L$ reaches any compatible class.

### Recovering the group

Set $L=N$. For any two nonisomorphic abelian groups of order $N$ there are divisors $m,r$ of $N$ with $m\ge2$ and $r<N$ for which [one minimum divided by the other](TongWorld/TorsionSeparation.lean) grows as $1/\epsilon$. Isomorphic groups have [identical minima](TongWorld/EquivMinimum.lean) at every positive tolerance.

At $\epsilon=1/t$, record whether the class contains a feasible $d$ with $2dN^{2N}<t^N$. The [integer test](TongWorld/GridDecision.lean) enumerates denominators and three vectors modulo $md$. For all sufficiently large $t$, agreement on the indicated pairs $(m,r)$ characterizes isomorphism simultaneously for all abelian group laws on two fixed sets of size $N$. The theorem gives no numerical threshold for $t$.

Fix a prime $p$ and put $N=p^2$. For [addition on the plane](TongWorld/PlaneClasses.lean) $\mathbb F_p^2$, the exponent is $N$ if $p$ divides $m$ and $\gcd(N,L)$ fails to divide $r$. In every other class it is $N-1$.

| Addition table at $m=p$ | Unrestricted | Coprime to $p$ | $d\equiv p\pmod{p^2}$ |
|---|---|---|---|
| $\mathbb Z/p^2\mathbb Z$ | $p^2-1$ | $p^2$ | $p^2-1$ |
| $\mathbb F_p^2$ | $p^2-1$ | $p^2$ | $p^2$ |

For arbitrary $m,L,r$, the [ratio of the plane minimum to the cyclic minimum](TongWorld/PlaneDivergence.lean) diverges exactly when $p^2$ divides $L$ and both $m$ and $r$ are divisible by $p$ only once. The ratio then has [order $1/\epsilon$](TongWorld/PlaneSeparation.lean). Otherwise it stays between positive constants. For instance, at $m=2$ and $d\equiv2\pmod4$, the cyclic exponent is three and the Klein four exponent is four.

The [commutation theorem](TongWorld/AdditionCommute.lean) gives an integral lift $H=T-mG$ with commuting matrices $H_i\operatorname{adj}(H_0)$ when $2d(N^2\epsilon)^N<1$. On the plane with $p$ dividing $m$, two independent translations [force $p^2$ to divide $d$](TongWorld/PlaneObstruction.lean). This also holds [eventually for the unrestricted minimum](TongWorld/PlaneMinimum.lean).

### Exact costs on two labels

For two labels, [rounding](TongWorld/BinaryRounding.lean) gives the first positive integer at least $\sqrt2/\epsilon$ congruent to $\pm2$ modulo $m$ whenever $0<m\epsilon\le1/8$. The same rule works for the coprime minimum if $m$ is odd. At even $m$ the [two leading constants](TongWorld/BinaryEvenLeading.lean) are

$$\epsilon D\longrightarrow\sqrt{2},\qquad \epsilon^2D_{\mathrm{cop}}\longrightarrow 3/4.$$

For even $m$ and $0<m\epsilon\le1/2000$, the [coprime minimum](TongWorld/BinarySquareBudget.lean) is exactly $a^2$, where $a$ is the first positive integer satisfying

$$a\equiv\pm1\pmod m,\qquad 3a^2+m^2\le4a^4\epsilon^2.$$

The [cluster points](TongWorld/BinaryExcess.lean) of $(\epsilon^2D_{\mathrm{cop}}-3/4)/\epsilon$ fill the interval $[0,\sqrt3\max(2,m-2)]$. At $\epsilon=1/n$, dropping the corner cost $m^2$ changes the predicted minimum at [logarithmically many](TongWorld/BinaryLogCount.lean) integer scales up to $X$ as $X$ grows. For example, at $m=2$ and $n=21728$ the first odd root above the leading threshold is $18817$. The [actual minimum](TongWorld/BinaryExamples.lean) is $18819^2$.

At $m=2$, [every even integer](TongWorld/BinaryOscillation.lean) $d\ge24$ occurs as the unrestricted minimum at $\epsilon=\sqrt2/d$. Thus the gcd with $m$ stabilizes while the exponent of two in the minimum takes every positive integer value at arbitrarily small tolerances.

### Several products on an addition table

Allow a sum of at most $R$ real products. The common grid clears the sum. Keep the same correction and Frobenius error as above. For fixed $N,m,R$ the [least denominator](paper/verified/RankBudgets.pdf) has the following orders.

| Budget | Unrestricted order | Construction |
|---|---|---|
| $R$ divides $N$ | $\Theta(\epsilon^{-(N/R-1)})$ | [Mixed radix carries](TongWorld/MultiUpper.lean) |
| $N-s\le R<N$ for some positive proper divisor $s$ of $N$ | $\Theta(1/\epsilon)$ | [Short recurrences](TongWorld/DeficitGrid.lean) |
| $R\ge N$ | Exactly one, even at zero error | [Real integral lift](TongWorld/TableLiftProduct.lean) |

For instance, on the cyclic group of order nine, three terms give exponent two. A wrap in the low digit translates the high digit by one. A scalar congruence for the [high numerator](TongWorld/RecordLift.lean) absorbs that translation modulo $md$. An [integer matrix with real spectrum](TongWorld/TwistedCycle.lean) realizes the scalar on the low digit.

On fifteen labels with $m=2$ and ten terms, the [integral energy bound](TongWorld/MultiSpacing.lean) excludes all $d\le5$ at $\epsilon=1/10$. The [progression](TongWorld/DeficitGrid.lean) admits $d=21$. The residue conditions in [Theorem 1](TongWorld/MultiExponent.lean) and [Theorem 2](TongWorld/DeficitExponent.lean) are sufficient.

### Comparing two progressions

Fix $d\equiv r\pmod L$ and $d\equiv s\pmod M$ as **alternative** conditions. Let $K$ be the [greatest divisor](TongWorld/ProgressionDivisor.lean#L14) of $L$ with $\gcd(K,M)\mid s$. Then $K\mid r$ [if and only if](TongWorld/ProgressionCompare.lean#L66) the ratio $D_{R,L,r}/D_{R,M,s}$ stays bounded as $\epsilon\downarrow0$ on every finite abelian addition table, for every $R\ge1$ and $m\ge2$.

If the test succeeds, the ratio is at most $L$ for all positive tolerances, including [transitive exact merges](TongWorld/ProgressionCompare.lean#L41). Otherwise a [prime power](TongWorld/ProgressionCompare.lean#L91) dividing $K$ suffices as both cyclic order and correction modulus to give a ratio of order $1/\epsilon$ at rank one. For $2$ and $3$ modulo $6$, the [comparison reverses](paper/verified/RankBudgets.pdf#page=80) between orders two and three.

### Every rank on a cyclic table

For cyclic addition of order $N$, [Theorem C](TongWorld/WindowAll.lean) determines the exponent for **every** $m\ge2$ and $1\le R<N$, with no residue restriction on $d$. It also applies to [record merges](TongWorld/WindowRecords.lean) with a cyclic labelling. Every transitive exact merge of prime cardinality admits such a labelling.

Let $\lambda$ be the [least integer](TongWorld/WindowMinimum.lean) $\ell\ge R$ such that $X^N-1$ divides $PQ$ over $\mathbb Z/m\mathbb Z$ for some monic $P,Q$ of degrees $\ell,R$. Then

$$N^{-\lambda}\le D_R(\epsilon)^R\epsilon^\lambda\le B_{N,m,R}\qquad(0<\epsilon\le1).$$

The log exponent is $\lambda/R$. The [finite search](TongWorld/WindowSearch.lean) scans $\ell=R,\ldots,N-1$ using a [cyclic convolution test](TongWorld/WindowFinite.lean). Its exhaustive coefficient enumeration can be expensive. For example, after importing `TongWorld.WindowSearch`, `#eval TongWorld.ArithmeticCuts.cycleScan 5 2 2 2 2` returns $4$, so the exponent is $4/2$.

For $N=p^a$ and $m=p^b$ with $p$ prime and $a,b\ge1$, let $c$ be the [largest degree](TongWorld/PowerFactor.lean#L12) at most $R$ of a monic divisor of $X^N-1$ modulo $m$. Even when $PQ$ has an [arbitrary extra factor](TongWorld/PowerFactor.lean#L32), the [exact numerator](TongWorld/PowerLevel.lean#L53) is $\lambda=\max(R,N-c)$.

The [degree algorithm](TongWorld/PowerDigits.lean) starts with budget $R$. Visit the largest $\min(a,b-1)$ indices $j$ in $a,a-1,\ldots,1$ in descending order. Take $p^j-p^{j-1}$ whenever it fits and deduct it from the budget. Finally take as much of $p^{a-\min(a,b-1)}$ as still fits. The total is $c$. For a [coprime part of the modulus](TongWorld/PowerLevel.lean#L70), combine this bound with the factor tests over the other residue fields. Run `python3 scripts/check_power.py` for independent finite checks.

At **prime order**, [modular powers](TongWorld/WindowReturns.lean) suffice. When $N^2$ divides $m$, take $\lambda=N-1$. Otherwise take the first $\ell\ge\max(R,N-R)$ for which each prime divisor $p\ne N$ of $m$ admits an integer $N-\ell\le s\le R$ with $p^s\equiv1$ or $p^{s-1}\equiv1\pmod N$. The primes can use different values of $s$.

| $N$ | $R$ | $m$ | Exponent | Lean |
|---|---|---|---|---|
| 11 | 3 | $11$ or $121$ | $8/3$ or $10/3$, respectively | [Eleven labels](TongWorld/ElevenGrowth.lean) |
| 13 | 5 | $2,3,5$ | $12/5,9/5,8/5$, respectively | [Three values](TongWorld/WindowExamples.lean) |
| 13 | 6 | $15$ | $8/6$. The optimal interval allows only $6$ at $p=3$ and only $5$ at $p=5$. | [Mixed modulus](TongWorld/WindowExamples.lean) |

### Prescribed denominators on cyclic tables

Fix $d\equiv r\pmod L$ and put $L_0=L/\gcd(L,r)$. [Theorem D](paper/verified/RankBudgets.pdf#page=3) gives two ways to keep the unrestricted exponent.

* If $\gcd(N,m,L_0)=1$, the [same finite test](TongWorld/ResidueFull.lean) works at every positive rank. For example, $N=13,m=15,R=6$ gives $8/6$ in every class.
* If $m=p$ is an odd prime and $N=p^a v$ with $a\ge1$ and $p\nmid v$, [every class](TongWorld/ResiduePower.lean) has exponent one for $N-v\le R<N$. On [45 labels at $m=3$](TongWorld/ResidueExamples.lean), this includes ranks $40$ through $44$ with $d\equiv1\pmod9$.

The second case uses an [identity over the integers](TongWorld/ResidueDigit.lean). Two different changes of coordinates on the same tensor give the required lift modulo $p$ and modulo $d$. This works even when the [polynomial splitting](TongWorld/ResidueObstruction.lean) used in the first proof is impossible. A [cyclic labelling](TongWorld/WindowRecords.lean) preserves every class minimum for the corresponding record merge. At $R\ge N$, the [exact minimum](TongWorld/ResidueFull.lean) is the first positive representative of the class for every finite abelian group.

[Theorem H](TongWorld/SeedClass.lean) also covers classes that require just part of a prime power. If $m$ is squarefree or [$N$ is prime](TongWorld/SeedPrime.lean), $\gcd(N,m,L)\mid r$ suffices. More generally this gcd condition works if each prime $p$ dividing $N,L_0$ with $b=v_p(m)\ge2$ satisfies $\lambda+R=N$ and $v_p(N)<b$. At [$N=9,m=L=27,R=2$](TongWorld/AxesExamples.lean), the classes $9,1$ give exponents $7/2,9/2$, respectively.

### When a denominator class costs more

On a cyclic group of order $N=p^a$ with $p$ prime and $a\ge1$, take $p\mid m$ and restrict to $d\equiv r\pmod L$ with $p\mid L$ and $p\nmid r$. Write $\mu=\max(R,N-\lfloor R/2\rfloor)$ for $1\le R<N$. [Theorem E](paper/verified/RankBudgets.pdf#page=3) gives

$$N^{-\mu}\le D_{R,L,r}(\epsilon)^R\epsilon^\mu,\qquad D_{R,L,r}(\epsilon)^R\epsilon^N\le B\qquad (0<\epsilon\le1).$$

Whenever the unrestricted degree $\lambda$ is less than $\mu$, [the ratio to the unrestricted minimum tends to infinity](TongWorld/BlockGap.lean). For sufficiently small tolerances every unrestricted minimizer is divisible by $p$. At $m=p$ the test $\lambda<\mu$ reduces to $3R<2N$. The proof uses [two disjoint kernels](TongWorld/BlockNullity.lean) whose vectors have the same [vanishing binomial moments](TongWorld/BlockMoments.lean).

### High ranks on abelian groups

Set $m=p$ prime and keep $1\le R<N$. [Theorem F](paper/verified/RankBudgets.pdf#page=4) gives exponent one in **every** denominator class under any one of the following sufficient conditions.

| Group condition | Sufficient rank | Lean |
|---|---|---|
| Direct factor of order $q=p^a\ge3$ that is cyclic | $R\ge (N/q)(q-\lfloor(q+2)/5\rfloor)$ | [Weighted coefficient](TongWorld/BlockPower.lean) and [product](TongWorld/BlockRank.lean) |
| Odd $p$ dividing $N$ | $7R\ge6N$ | [Uniform bound](TongWorld/BlockBinary.lean) |
| Odd $p\ne7$ dividing $N$ | $6R\ge5N$, or $5R\ge4N$ at $p=5$ | [Integer rounding](TongWorld/BlockFifths.lean) |
| $p=2$ and $4\mid N$ | $16R\ge13N$ | [Binary factors](TongWorld/BlockBinary.lean) and [Klein four group](TongWorld/BlockKlein.lean) |

The [uniform exponent results for exact record merges](TongWorld/BlockRecords.lean) apply on a transitive orbit. For general $m$ and $N=sn$, $n\ge2$, the [complementary rank argument](TongWorld/BlockDivisor.lean) gives exponent one at $N-s\le R<N$ whenever $\gcd(n,m^n,L)\mid r$.

### Two products in a unit class

At $N=p^a\ge4$ on a cyclic group, [Theorem G](paper/verified/RankBudgets.pdf#page=4) gives the **exact exponent $N/2$** for $R=2$ whenever $p\mid m$, $p\mid L$ and $p\nmid r$. This includes correction moduli divisible by $p^2$ and progressions modulo arbitrarily high powers of $p$. The [unrestricted minimum](TongWorld/KoszulRecords.lean) is eventually divisible by $p$ whenever $p\mid m$.

If $p^2\nmid L$, the [test covers every class](TongWorld/KoszulClasses.lean). All remaining classes have the unrestricted exponent $\lambda/2$. In particular, when $m=L=p$ the zero class has exponent $(N-2)/2$. Every nonzero class costs one extra power of $1/\epsilon$. On four cyclic labels at $m=2$ this gives exponents one for even denominators and two for odd ones. At $N=m=3$ rank two already gives exponent one in all classes.

In the [binomial coordinates](TongWorld/KoszulCoordinates.lean), small determinants would force the approximation modulo $p$ onto [three coordinate axes](TongWorld/KoszulCorner.lean). A [square Koszul minor](TongWorld/KoszulMinor.lean) of the residual is then nonsingular over the field. Its [integer volume bound](TongWorld/KoszulVolume.lean) gives the sharp power. The theorem also applies to [exact transitive merges of prime size](TongWorld/KoszulRecords.lean) for $p\ge5$.

### Fixed rank at prime-power order

Let $N=p^a\ge3$ and $1\le R<N$. If $p\mid m$ and $p\nmid d$, every feasible denominator satisfies the [lower bound](TongWorld/TargetGrowth.lean)

$$1\le d^R(C\epsilon)^\ell,\qquad \ell=\min(N,2(N-R),\lfloor(3(N-R)+5)/2\rfloor).$$

For $p\mid m$, $2\le R\le N/2$ and $3R\le N+5$, classes with $p\mid L$ and $p\nmid r$ have [exact exponent $N/R$](paper/verified/RankBudgets.pdf#page=5). The unrestricted minimum is eventually divisible by $p$ when $p\mid m$. For $3R\le N+2$, a [single multiplier](TongWorld/PencilBound.lean) works for both target kernels. To extend the range, [choose two multipliers](TongWorld/MiddleChoice.lean), [combine the two witnesses](TongWorld/MiddleMatrix.lean) in a one-parameter matrix and [lift its minor](TongWorld/ParamBridge.lean) using at most $2\ell+1$ integer trials.

If $p^2\nmid m$ or $N$ is prime, [every remaining class](TongWorld/MiddleClasses.lean) has exponent $\lambda/R$ in this range. At $m=p$ the two exponents differ by exactly one. On sixteen labels at rank seven with $m=2$, the classes $3,2$ modulo $8$ give exponents $16/7,9/7$ respectively.

A separate [leading-position argument](TongWorld/AxesGrowth.lean) gives the same bounds for $R\ge2$ and $R+\lfloor R^2/2\rfloor\le N$. At [rank four](TongWorld/FourLarge.lean), the exponent in classes forcing $p\nmid d$ when $p\mid m$ is $N/4$ for every $N=p^a\ge8$.

For $m=p$ and $N=p^a$, a [signed coefficient split](TongWorld/HighSplit.lean) gives $D_{R,L,r}(\epsilon)^R\epsilon^\ell\le B$ for each fixed progression when $1\le R\le\ell<N$ and $4N\le2R+3\ell+2$. We obtain [every class through rank three](TongWorld/HighClasses.lean). In particular, at rank three the exponent of a class forcing $p\nmid d$ is one for $N=4$, $4/3$ for $N=5$, and $N/3$ for $N\ge7$.

### A common formula for prime powers

For $N=p^a$, $m=p$ and $1\le R<N$, write

$$s(N,R)=\max(R,\min(N,\lfloor(4N-2R)/3\rfloor)).$$

In any fixed progression [the upper bound](TongWorld/SplitLevel.lean) is $D_{R,L,r}^R\epsilon^{s(N,R)}\le B$ for $0<\epsilon\le1$. [Corollary 2](paper/verified/RankBudgets.pdf#page=7) determines the exact exponent if **any one** of the following holds.

* $N\le19$
* $R\le11$
* $3R\le N+5$
* $4N\le5R+2$

In these ranges the [exact exponent](TongWorld/RankEleven.lean#L35) is $s(N,R)/R$ if the class excludes multiples of $p$, and $\max(R,N-R)/R$ otherwise. The second formula also holds outside these ranges by [the valuation argument](TongWorld/SeedPrime.lean).

In the same ranges the [ratio to the unrestricted minimum diverges](TongWorld/RankEleven.lean#L52) exactly when $p\mid L$, $p\nmid r$ and $5R+3\le4N$. This includes rank eight at order eleven. At $N=m=11$, the exponents for denominators prime to eleven are $11/R$ through rank five, [then $5/3,10/7,9/8$](TongWorld/TriEleven.lean) at ranks six through eight, then one.

At $N=m=13$ the corresponding list is $13/R$ through rank six, [$12/7,3/2,11/9$](TongWorld/TriThirteen.lean) at ranks seven through nine, then one. The [odd-order argument](TongWorld/OddProfile.lean) reduces the three middle cases to [four finite tables](TongWorld/ThirteenTables.lean) with [verified coverage](TongWorld/ThirteenMarks.lean).

At $N=16$, $m=2$ and $R=8$, requiring an odd denominator changes the exponent from one to two. The [full classification](TongWorld/SixteenSplit.lean) gives the following exponents for any progression of odd denominators.

| Rank budget | 1–8 | 9 | 10 | 11 | 12 | 13–15 |
| --- | --- | --- | --- | --- | --- | --- |
| Exponent | $16/R$ | $5/3$ | $7/5$ | $14/11$ | $13/12$ | $1$ |

The [seventeen-cycle](paper/verified/RankBudgets.pdf#page=60) and [nineteen-cycle](paper/verified/RankBudgets.pdf#page=64) give the exponents below for progressions excluding multiples of $p$. In other classes the exponent is $\max(R,N-R)/R$.

| $N=m=p$ | Rank budgets and exponents | Last rank with a diverging ratio |
| --- | --- | --- |
| [17](TongWorld/SeventeenSplit.lean) | $17/R$ up to rank 8, $16/R$ at 9 and 10, $15/11$ at 11, $14/R$ at 12 and 13, then one | 13 |
| [19](TongWorld/NineteenSplit.lean) | $19/R$ up to rank 9, $18/R$ at 10 and 11, $17/12$ at 12, $16/R$ at 13 and 14, then one | 14 |

The proof takes [one contraction in each mode](TongWorld/MixedRule.lean). Each product contributes [rank at most two](TongWorld/MixedRank.lean) to the resulting skew matrix. Three configurations at [order seventeen](TongWorld/SeventeenWeights.lean) and two at [order nineteen](TongWorld/NineteenWeights.lean) use a [weighted polynomial change](TongWorld/WeightDetect.lean). The [dimension bound on each final interval](TongWorld/TailOrders.lean) allows a switch to the opposite summand when too many pivots occur near the end.

The [two-parameter argument](paper/verified/RankBudgets.pdf#page=42) combines two shifts for each kernel, then interpolates between the two targets. For $N=p^a$, $p\mid m$, $p\nmid d$ and $k=N-R$, the [lower numerator](TongWorld/DuoGrowth.lean) reaches $\min(N,k+8)$ for $k\ge8$, $\min(N,k+9)$ for $k\ge10$ and [$\min(N,k+11)$](TongWorld/RankEleven.lean#L12) for $k\ge12$. The [order-sixteen proof](paper/verified/RankBudgets.pdf#page=58) also uses [five checked tables](TongWorld/SixteenSizes.lean) for the four intermediate ranks.

For $N=m=23$ and $R=11$, the exponent [rises from $12/11$ to $23/11$](paper/verified/RankBudgets.pdf#page=44) when a progression excludes multiples of $23$. Each of the three kernels has at least twelve independent vectors. The [choice of source](TongWorld/SwitchMatrix.lean) permits a different kernel to supply the first pivot when it can handle both targets. When $N-R\ge13$, the [same source](TongWorld/FoldEleven.lean#L126) works for both targets.

The order of the first contraction matters. For $N=2k+b$, $R=k+b$, $k\ge11$ and $b\ge0$, an [integral tensor example](TongWorld/ShiftExample.lean) defeats every multiplier at the least order $b+2$. Raising the order by three succeeds on that same tensor. The [proof](paper/verified/RankBudgets.pdf#page=45) isolates a limitation of the method. The general formula for classes excluding multiples of $p$ remains open here, including $N=m=23$, $R=12$.

### Transfer to other moduli and exact merges

Suppose $2R\le N=p^a$ and either $R\le11$ or $3R\le N+5$. If $p$ divides the correction modulus $m$, then every class excluding multiples of $p$ has [exponent $N/R$](TongWorld/FullPeriod.lean). The unrestricted minimum is eventually divisible by $p$. The proof [reduces to one class](paper/verified/RankBudgets.pdf#page=68) by multiplying the denominator by at most $p$ to reach $1\bmod p$.

If $N=p$, $p^2\nmid m$ or $p^2\nmid L$, the [remaining classes](TongWorld/FullTransfer.lean) have exponent $\lambda/R$. At prime order the formula applies to every [transitive exact record merge](TongWorld/FullPeriod.lean#L39) in this rank regime, for every correction modulus and every fixed progression.

For [seven cyclic labels](TongWorld/TriSeven.lean) with $m=7$, classes excluding multiples of seven have exponents $3/2$ at rank four and $6/5$ at rank five. The proof [tests both summands](TongWorld/SevenDetect.lean) using the same [triangular minors](TongWorld/TriPattern.lean) as on eight labels.

On [nine cyclic labels](TongWorld/TriNine.lean) at $m=3$ the exponents for denominators prime to three are $9/R$ through rank four, $8/R$ for ranks five and six, and one for ranks seven and eight.

Over any field the [signed split with two reversed inputs](TongWorld/AxisIff.lean) exists for $1\le R\le\ell<N$ exactly when $s(N,R)\le\ell$. The necessity proof uses [specified zeros in the two input matrices](TongWorld/AxisBudget.lean). It leaves the optimum for unrestricted splits open.

### All ranks on eight cyclic labels

For $N=8$ and $m=2$, [Theorem K](paper/verified/RankBudgets.pdf#page=6) gives the [complete table](TongWorld/FourEight.lean). A progression forces odd denominators exactly when $2\mid L$ and $2\nmid r$.

| Rank | 1 | 2 | 3 | 4 | 5 | 6 | 7 |
|---|---|---|---|---|---|---|---|
| Odd denominators forced | $8$ | $4$ | $8/3$ | $2$ | $7/5$ | $1$ | $1$ |
| Even denominators allowed | $7$ | $3$ | $5/3$ | $1$ | $1$ | $1$ | $1$ |

At rank four, [twenty triangular minors](TongWorld/FourBank.lean) of size sixteen cover [all possible leading positions](TongWorld/FourCover.lean) of the three kernels. At rank five, [two sizes of minors](TongWorld/TriDetect.lean) give the [sharp lower bound](TongWorld/TriEight.lean). Both lower bounds for odd denominators hold for every even $m$. At $R\ge8$ the least positive representative works at zero error.

### Five records

Even without a residue restriction, increasing the correction modulus from $5$ to $25$ changes the exponent for both two and three products. For a transitive [exact merge on five records](TongWorld/FiveRecords.lean), let $D_R$ be the least denominator at budget $R$. [Theorem 3](TongWorld/FiveExponent.lean) gives $D_R(\epsilon)=\Theta(\epsilon^{-\alpha_R})$ for every fixed $m\ge2$.

| Condition on $m$ | $\alpha_1$ | $\alpha_2$ | $\alpha_3$ | $\alpha_4$ | $\alpha_{R\ge5}$ |
|---|---|---|---|---|---|
| $25$ divides $m$ or some prime divisor is $2$ or $3$ modulo $5$ | $4$ | $2$ | $4/3$ | $1$ | $0$ |
| All other cases, including $m=5,11,55$ | $4$ | $3/2$ | $1$ | $1$ | $0$ |

A small denominator would force a [common integer relation](TongWorld/FlatCut.lean) across four slices. At a prime congruent to $\pm2$ modulo five, a [translation orbit](TongWorld/FiveCut.lean) rules it out. Modulo $25$, two relations would give an [impossible convolution](TongWorld/FiveSquare.lean). In the second row, a [quadratic and a cubic recurrence](TongWorld/FiveCompanion.lean) give matching constructions. Only the first thirteen sequence entries affect the tensor error.

### Prime cycles and seven records

For prime $N$ and $1\le R<N-1$, [Theorem 4](TongWorld/PrimeSlices.lean) gives $d^R(N\epsilon)^{N-1}\ge1$ if either $N^2$ divides $m$ or some prime divisor $p\ne N$ of $m$ has multiplicative order greater than $R$ modulo $N$. In the first case an [integral cyclotomic basis](TongWorld/PrimeSquareCut.lean) rules out two simultaneous relations. In the second case [translation orbits](TongWorld/PrimeCut.lean) rule out even one.

For $N=2r+1\ge5$ prime the [two-product exponent](TongWorld/OddExponent.lean) is completely determined by the correction modulus. Here $D_2(\epsilon)=\Theta(\epsilon^{-\alpha_2})$ without a residue restriction on $d$.

| Condition on $m$ | $\alpha_2$ | Examples at $N=11$ |
|---|---|---|
| $N^2$ divides $m$ or some prime divisor $p\ne N$ has $p^2\not\equiv1\pmod N$ | $(N-1)/2$ | $m=2,22,121$ |
| All remaining moduli | $(N-2)/2$ | $m=11,23,43,11\cdot23^2$ |

The smaller exponent occurs [if and only if](TongWorld/OddRecords.lean) $X^N-1$ factors modulo $m$ as $X-1$ times monic quadratics with constant term one. This criterion also applies to transitive exact merges of $N$ records. On cyclic groups of odd composite order $N\ge5$ such a factorization is still sufficient. For example $N=p^k$ and $m=p$ for an odd prime $p$ always give exponent $(N-2)/2$. The [odd-cycle upper bound](TongWorld/RadialLift.lean) gives $O(\epsilon^{-(N-1)/2})$ for every modulus.

On seven labels [Theorem 5](TongWorld/SevenExponent.lean) gives the following complete list. Check the rows from top to bottom, using the first one that applies. Here the exponent $\alpha_R$ means $D_R(\epsilon)=\Theta(\epsilon^{-\alpha_R})$ at fixed $m$ without a residue restriction on $d$.

| Condition on $m$ | Example | $\alpha_2$ | $\alpha_3$ | $\alpha_4$ | $\alpha_5$ |
|---|---|---|---|---|---|
| $49$ divides $m$ or a prime divisor is $3$ or $5$ modulo seven | $3,49$ | $3$ | $2$ | $3/2$ | $6/5$ |
| A prime divisor is $2$ or $4$ modulo seven | $2,14$ | $3$ | $4/3$ | $1$ | $1$ |
| All remaining moduli | $7,29$ | $5/2$ | $4/3$ | $1$ | $1$ |

For every row the exponents at ranks one and six are six and one respectively. At rank seven and above $D_R=1$. These limits apply to any transitive [exact merge of seven records](TongWorld/SevenRecords.lean). For instance $7,14,49$ agree modulo seven but give three different exponent lists.

The full classification for noncyclic groups and the general residue classification for several products remain open here.

### The leading constant for a cut

A single cut of a tensor with shared indices has crossing dimension $N$, the product of the dimensions shared across the cut. Allow an unrestricted integral correction times $m\ge2$. For a rational output of rank at most $R$ and relative Frobenius error at most $\epsilon$, how small can its common denominator be? For fixed $m,N$ and $1\le R<N$, the answer as $\epsilon\to0^+$ is

$$
d_*\sim\left(\frac{\sqrt{1-R/N}}{\epsilon}\right)^{\max\{1,(N-R)/R\}}.
$$

[The proof](TongWorld/CutAsymptotics.lean) also applies with $\gcd(d_*,m)=1$ imposed on the search. It combines a lower bound from the error matrix with a Chinese remainder construction on two rectangular factors. The [arithmetic proof map](docs/RESEARCH_NOTES.md#arithmetic-tensor-geometry) covers growing dimensions, the distinct cyclic tensor problem, and earlier work.

If one cut crosses every shared index, [the same leading term holds for one tensor serving all cuts](TongWorld/TensorShared.lean). It holds both under a CP rank budget and under a common rank budget on all flattenings. The [construction](TongWorld/TensorUpper.lean) works for any indicator tensor. The matching lower bound uses a cut that can identify the occupied entries from either side.

The integer minima can differ even when the leading terms agree. Take $1\le N-R\le R$ and $u=\sqrt{1-R/N}/\epsilon$. At every positive multiple $u$ of $m$, the unrestricted minimum for the identity matrix is $u$. The three-way diagonal needs $u+1$ under either tensor budget. For instance, at $N=m=2$, $R=1$ and $\epsilon=\sqrt{1/2}/2$, [the minima are 2 and 3](TongWorld/RoundingExamples.lean).

More generally, suppose two constrained cuts each identify the occupied words on both sides and the two occupied blocks intersect only on those words. With the same rank range, the minimum under either tensor budget is the first integer at least $u$ congruent to $\pm1$ modulo $m$ whenever $u\ge3m/\sqrt{2}$. The [energy bound](TongWorld/DoubleEnergy.lean) explains this rounding rule. The [coefficient is optimal uniformly in the modulus](TongWorld/SharpRounding.lean), already for three labels and rank two. At modulus 255, [a case below the threshold](TongWorld/RoundingExamples.lean) has minimum 749 while rounding gives 764.

### How the family of cuts changes the denominator

For the diagonal tensor on $N$ labels, require one output with rank at most $N-1$ on each chosen cut. Write $D_{\rm mode}$ for all one-coordinate cuts, $D_{\rm all}$ for all bipartitions, and $D_{\rm CP}$ for the CP rank constraint. The [ratio theorem](TongWorld/HighPrecision.lean) gives, for any factor $M$, instances at arbitrarily small positive tolerance with

$$M D_{\rm mode} < D_{\rm all} = D_{\rm CP}.$$

For any given $M,H\ge0$ we can choose a prime $p$ and a denominator $d$ with $p\mid d^2+1$ so that the same modulus and tolerance $\epsilon=\sqrt{2/3}/d$ work for **every** number of coordinates $2\lfloor\log_2 p\rfloor+1\le K\le d$. Take $N=3K$. The mode minimum is $d$, while both other minima equal $a=\lceil pu/(u+1)\rceil$. Throughout this interval $u>H$, $H\epsilon<1$, and $H/(H+1)<a/p<1$. Both coprimality conventions give these values. The prime and dimensions vary with the desired bounds.

The [same calculation](TongWorld/CoordinateGap.lean) applies to a small example outside this interval. With $p=13$, $d=5$, 12 coordinates and 36 labels, the answers are **5, 7 and 7**. The [construction](TongWorld/SlotPacking.lean) assigns a different triple of labels to each mode. The [lower bound](TongWorld/PrimeGap.lean) counts errors in both triangular parts of each block.

### Exact arithmetic tests

Assume $1\le N-R\le R$ and constrained separating cuts whose occupied blocks intersect pairwise only on the supported words. For three such cuts and a prime power $m\ge3$, [signed rounding holds for $u>(m-2)/2$](TongWorld/TripleRounding.lean). At equality every odd prime power $m\ge5$ gives $m-2$ instead of $m-1$. For primes $m\ge5$, [two cuts suffice](TongWorld/PrimeLarge.lean) above the same threshold.

For $m\ge5$ a prime power, the [full formula](TongWorld/PowerProfile.lean) holds with $K\ge\lceil m/2\rceil^2$ independent cuts. For [primes](TongWorld/PrimeProfile.lean) it suffices that $2K\ge\lfloor m/2\rfloor^2$. The minimum is $1$ for $u\le1$ and follows signed rounding for $u>m-1$. In between, take $c=\lceil mu/(u+1)\rceil$ if $\gcd(c,m)=1$, and $c+1$ otherwise. The answer is unchanged by imposing coprimality.

For arbitrary $m\ge2$, put $s=N-R$ and retain $1\le s\le R$. The [finite reduction](TongWorld/CapacityMinimum.lean) works at every positive tolerance when $K\ge\min\{(3m-2)^2,\max\{(m-2)^2,4s\}\}$. The [integer search](TongWorld/RationalMinimum.lean) takes $s,R,m$, the numerator and denominator of $\epsilon^2$, and a coprimality flag. It can take exponential time in $N$. For the eight-way diagonal on three labels the seven unreserved coordinates give 127 independent cuts. The [example at modulus ten](TongWorld/TenExample.lean) gives denominators 6 and 7 for unrestricted and coprime search, respectively. After building the project, run the following in a Lean file.

```lean
import TongWorld.RationalMinimum
open TongWorld.ArithmeticCuts
#eval denominatorSearch 1 2 10 1 6 false
#eval denominatorSearch 1 2 10 1 6 true
```

## Try the observer test

Measure the same sample under four conditions. All four readings lie within the instrument tolerance of a single value. How likely is a second sample to pass the same test?

The [interactive study](https://world.stonezhang.com/#tab-observer) lets you change the readings and tolerance. Under independent uniform readings on $[0,1]$, a tolerance of $0.15$ allows a range of $0.30$. This occurs with probability $4(0.30)^3-3(0.30)^4=0.0837$.

Now let a fair coin choose between uniform sampling and uniform sampling restricted to passing records. A fresh coin for each sample leaves the next pass probability at 54.185%. With one coin shared by the two samples, a first pass raises it to about 92.9%. Both experiments give exactly the same distribution for the first record.

For categorical readings, vary the number of outcomes independently of the number of profiles the observer can store. With three possible readings per cell and two available profiles, 4,941 of the 531,441 possible three-by-four records pass. [Exact calculation](paper/derivations/observer-general.tex) · [Reproduce the counts](scripts/check_observer_small_arrays.py)

## Visual Highlights

### Crystallization on (S¹)ⁿ

![Circle phases, their resultant, and the free-energy minimum across the continuous transition](assets/animations/crystallization_phase_transition.gif)

The von Mises sample follows the equilibrium tilt while the free-energy minimum leaves zero at $\gamma=1$, where the critical radial exponent has quartic stiffness $3/4$. [Paper II](paper/ConfigurationStatisticalMechanics.pdf#page=9) · [Circle crystallization](TongWorld/ConfigurationSpaceCrystallization.lean) · [Critical fluctuations](TongWorld/CriticalFluctuations.lean)

### Collective Law Agreement

![Four-law interface network beside the equilibrium dominant-law fraction](assets/animations/heterogeneous_law_unification.gif)

Independent bubbles induce the dense Potts coupling, with a dominant-fraction jump from $1/4$ to $3/4$ at $\gamma_c=3\log 3/\log(1+0.9^2/2)\approx9.69$. [Paper II §9](paper/ConfigurationStatisticalMechanics.pdf#page=24) · [Law unification](TongWorld/HeterogeneousLawUnification.lean)

### Confinement and Phase

![Witten potential and ground state beside plaquette states with equal diagonal probabilities and opposite flip signs](assets/animations/witten_and_topological_phase.gif)

The von Mises density gives the Witten ground state $\sqrt{\rho_h}$, and the two loop witnesses have identical diagonal weights and opposite flip eigenvalues. [Monograph on localization](paper/TongWorld.pdf#page=46) · [Monograph on phase](paper/TongWorld.pdf#page=66) · [Witten conjugation](TongWorld/EndogenousGeometryAndOS.lean) · [Phase witness](TongWorld/QuantumPhaseIdentifiability.lean)

## Papers and formalization

- **Observer constraints.** [Posterior Prediction under Empirical Distortion Constraints](paper/ObserverConstraints.pdf) proves a finite bound and limiting posterior for general observations under bounded loss. It develops sharper bounds for binary responses. [LaTeX](paper/ObserverConstraints.tex) · [General measurement theorem](paper/derivations/observer-general.tex)
- **Paper I.** [Poisson Limits for Cyclic Components in Conditioned Tournaments](paper/OrderSelection.pdf) develops finite operational order selection, autonomous memory, modular architecture, and the full tournament Poisson window. [Earlier version on Zenodo](https://doi.org/10.5281/zenodo.25026111) · [LaTeX](paper/OrderSelection.tex)
- **Paper II.** [Phase Transitions and Fourier Mode Selection on the Torus](paper/ConfigurationStatisticalMechanics.pdf) develops continuous crystallization, law identifiability and competition, critical fluctuations, sparse thresholds, and heterogeneous Fourier-flow selection. [Earlier version on Zenodo](https://doi.org/10.5281/zenodo.25026113) · [LaTeX](paper/ConfigurationStatisticalMechanics.tex)
- **Monograph.** [Selection and Reconstruction in Random Constraint Systems](paper/TongWorld.pdf) connects the foundations and statistical results to multiscale reductions, relational homology, observers, and conditional geometric, quantum and gravitational reconstructions. [Earlier version on Zenodo](https://doi.org/10.5281/zenodo.25026294) · [LaTeX](paper/TongWorld.tex)
- **Lean 4 library.** The [Lean sources](TongWorld/) verify statements under the hypotheses in their declarations. [Formalization guide](docs/RESEARCH_NOTES.md#reading-the-verification-results) · [Axiom audit](Audit.lean)

The [release archive](paper/archive/) preserves earlier manuscripts. The [research notes](docs/RESEARCH_NOTES.md) collect the assumptions, worked examples, open problems and third-party proof credits. The [previous documentation](https://github.com/tongmd/tongWorld/tree/35f699f89d3e15f0c5116a6e098aeb932b28dd57/docs) records the earlier release.

## Computational Crystallization Theorem

Finite-alphabet fixed-point memory is bounded by the feedback vertex number. A packing of disjoint cycles gives independent symbols in the fixed-state set. With a positive edge cost and a hard memory demand, the minimal loopless architectures are isolated reciprocal latches. In the tournament task, consistency selects cyclic triples within a total condensation order. Their exact hard-trimer partition function gives the cubic equation of state. A sparse ternary filtration yields cyclic coarse graphs at successive thresholds in one graph.

[Lean theorem module](TongWorld/ComputationalCrystallization.lean) · [Crystallization results](experiments/crystallization_results.json) · [Experiment driver](scripts/run_crystallization_experiments.py).

## Full tournament critical window

Start with a uniform prior on labelled tournaments. Condition on success in independent signed single-parent tasks with zero repair budget. Take $N=\lfloor 2n^3(\log n+t)\rfloor$ and no memory weight. The probability of an acyclic tournament tends to $\exp(-e^{-t}/3)$. The number of three-vertex strong components converges in total variation to $\operatorname{Poisson}(e^{-t}/3)$. The [Boolean experiment](TongWorld/SignedTournamentWindow.lean), [labelled recurrence](TongWorld/TournamentWindow.lean), [large-component bound](TongWorld/StrongComponentTail.lean) and [event probabilities](TongWorld/TournamentPosterior.lean) are checked together.

For a finite transitive action on at least two symbols, the exact penalty is $\kappa_n=1-B_{\alpha_n}$ for $\alpha_n<1$. The [action theorem](TongWorld/SharpTournamentWindow.lean) allows varying exponents. [Fallible records](TongWorld/NoisyTournamentWindow.lean) multiply the penalty in the episode scale by the recording contrast. [First-order calibration](TongWorld/BurnsideDrift.lean) can move the Poisson window when the exponent approaches neutrality.

The [critical-window figure](paper/figures/fig2_statmech_eos_scaling.pdf) distinguishes full censuses from larger modular-only curves. The exact census checks the score identity on every six-vertex tournament; the largest ratio of span to cyclic triangles is $2$ overall and $13/8$ among strongly connected tournaments.

## Order selection theorem

The focused paper and Section 7 of the monograph prove a finite mechanism for common dependency order. The prior is uniform on all tournaments on $n$ vertices. Independent local Boolean tasks must be satisfied with a freshly sampled intervention budget. Ordered worlds need no repair; every cyclic world has failure probability at least q₀/(8n³), where q₀ is the chance of zero budget. Conditioning on N successful tasks gives

$$
P(\mathrm{ordered}\mid\mathrm{successes})\geq
\frac{n!}{n!+(2^{\binom n2}-n!)(1-q_0/(8n^3))^N}.
$$

For $q_0>0$ the posterior tends to one at fixed $n$. On sparse graphs the selected class is the set of DAGs. Disjoint triangles strengthen the certified elimination rate, and the uniform tournament prior admits an explicit O(n⁵) sufficient sample size at fixed budget mass and target error. Conditioning on a failure fraction below the one-task gap preserves exponential concentration. Shared budgets, full budgets and all-copy rules give explicit controls.

[中文证明说明](docs/RESEARCH_NOTES.md#finite-task-example) · [Main formal theorem](TongWorld/TemporalSelectionMain.lean) · [Operational model](TongWorld/TemporalSelectionModel.lean) · [Robustness](TongWorld/TemporalSelectionRobustness.lean) · [Shared-budget counterexample](TongWorld/SharedBudgetControl.lean).

## Verification status

**4,109 public theorems in 1180 Lean modules.** The [kernel audit](docs/verification/current-kernel-audit.log) covers 22,814 theorem declarations among 43,352 safe declarations. The project checks found no proof placeholders or custom axioms. These counts describe the formal library. They do not measure the percentage of prose formalized.

Hierarchical pattern selection couples local consistency to autonomous
Boolean memory. The guaranteed budget bounds the maximum number of
vertex-disjoint cycles in the selected worlds. Their strongly connected
components carry a canonical partial order. The [six-vertex census](experiments/hierarchical_selection_results.json)
distinguishes one-clamp feedback sets from the larger class selected by
a one-clamp operational floor. The [phase diagram](paper/figures/hierarchical_phase_diagram.pdf)
and its [driver](scripts/run_hierarchical_selection_experiments.py) are included.

Positive zero-budget mass yields an exact one-bit memory phase transition.
With zero budget, the transition extends to multiple bits. The selected
modular tournaments have disjoint cyclic triples and a total
condensation order of depth $n-2m$. Graded memory weights can grow both the
number of modules and the order depth while the modular posterior tends
to one along a polynomial episode schedule. A single monotone filtration
can merge SCCs across scales. From a tournament base layer, a second
cyclic quotient requires reciprocal edges.
The [exact census](experiments/modular_hierarchy_results.json) covers all
32,768 six-vertex tournaments. [Four-panel figure](paper/figures/modular_hierarchy_phase_transition.pdf).

The formal library covers finite and continuous probability, clocks and causal geometry, spectral operators with explicit unbounded domains, quantum information, and actual field and metric actions. The [build report](docs/verification/current-build.json) gives the checked declaration counts, exact source hashes and complete axiom output. The [source inventory](docs/theorem-inventory.json) lists each checked public declaration. The general measurement theorem in the observer paper has an analytic proof.

The major continuous chains now include the ergodic clock limit, Gaussian normalizers and moments, heat resolvents, spectral logarithm and strong evolution, actual recursive random-access channels, mixed-state storage bounds, field stationarity, and the Einstein–Hilbert equation with the stated matter-action convention. The [theorem explorer](https://world.stonezhang.com/#theorems) links declarations to their source lines.

The [GitHub workflow](https://github.com/tongmd/tongWorld/actions/workflows/build.yml) repeats the Lean and paper checks on every push. The source inventory checks module and public-theorem coverage. The kernel scan traverses every safe project declaration, including private and generated proofs and unused definitions, and rejects unapproved axioms. The complete run also checks its proof-input hashes.

## Reproduce

Install [elan](https://github.com/leanprover/elan) and a LaTeX distribution including `latexmk`, `newtx`, TikZ and PGFPlots. The Lean toolchain and mathlib release are both pinned to v4.19.0. From the project root:

```sh
git clone https://github.com/tongmd/tongWorld.git
cd tongWorld
lake exe cache get
make check
```

Run `make verified` to check the note references and build all eight proof notes. The reference checker resolves file names and declarations. The proof check itself is `make lean`. An equivalent batch query for the public axiom lists is `lake env lean scripts/PublicAudit.lean` after `lake build TongWorld`. The standard CI path retains `Audit.lean` and the independent whole-environment scan.

Run `make lean` or `make paper` independently. The Lean target builds every module and writes public and kernel reports to `build/axioms.log` and `build/kernel-audit.log`, with the exact inputs in `build/proof-source-hashes.json`. The LaTeX target builds all four active manuscripts in `build/latex-intermediates/`. It copies the four active PDFs to `paper/`. The original releases are indexed in the archive. The checked-in `lake-manifest.json` pins mathlib v4.19.0 and its transitive dependencies; keep it when reproducing the build. Run `lake update` only when intentionally refreshing the dependency lockfile.

The CI workflow checks Lean and the four active manuscripts, uploads the PDFs and audit logs, and repeats the law selection, complete derivation and Phase V drivers for hash verification. Do not infer proof validity from the presence of a file or a CI configuration.

Reproduce the [numerical results](experiments/order_selection_results.json) and [vector figures](paper/figures/order_selection_experiments.pdf) with Python 3, NumPy, and Matplotlib.

```sh
python3 scripts/run_crystallization_experiments.py
python3 scripts/run_order_selection_experiments.py
python3 scripts/run_hierarchical_selection_experiments.py
python3 scripts/run_modular_hierarchy_experiments.py
```

Run the exact observer checks with Python 3.10 or newer. The larger numerical studies also use NumPy, SciPy and Matplotlib.

```sh
python3 scripts/check_observer_small_arrays.py
python3 scripts/run_observer_constraints_experiments.py
python3 scripts/run_observer_controls.py
```

## Scope

The library certifies mathematical consequences of explicit hypotheses. Extension of the finite intervention result to physical clocks, continuum emergence, operational interpretation and gravitational dominance remain physical research questions. Named external background results, including full quantum-field reconstruction and curved-manifold heat coefficients, are identified separately from the proofs supplied here. Local action stationarity and its Einstein equation are checked under the stated regularity and boundary assumptions.

See [CITATION.cff](CITATION.cff) for citation metadata and [LICENSE](LICENSE) for Apache-2.0 terms. [NOTICE](NOTICE) points to the retained third-party attributions.
