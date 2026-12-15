# TongWorld research notes

## What can an observation select?

Let a world have prior law π and let an operational test have success likelihood ℓ(w). For an event A, conditioning gives

$$
P(A\mid S)=\frac{\int_A \ell(w)\,d\pi(w)}{\int \ell(w)\,d\pi(w)},
\qquad P(S)>0.
$$

This identity identifies the quantity each model must derive. A likelihood constant in the world leaves the prior unchanged. If a good class has prior mass α>0 and passes all independent trials, and each competing world has per-trial success probability at most 1−ε, the posterior odds of the competitor class are at most ((1−α)/α)(1−ε)^N. Independence is conditional on the world. A budget drawn once and shared by every trial can invalidate the product.

### General measurements and finite memory

A reading may be a category, a real number or a vector. The number of distinct predictions available at each action is a separate modeling choice. For a compact prediction space with bounded loss uniformly continuous in the prediction, a finite grid can approximate every prediction to a prescribed loss error. The grid size determines the precision cost of a readout table. The number of context labels determines how many columns it can distinguish. [General theorem and proof](../paper/derivations/observer-general.tex)

The [interactive test](https://world.stonezhang.com/#tab-observer) compares independent and shared rules. Write $p$ for the unrestricted pass probability. One rule samples unrestricted records and the other draws from the same law conditioned on passing. With equal prior weights, independently redrawing the rule gives the next record pass probability $(1+p)/2$. Sharing one rule gives $(1+p^2)/(1+p)$ after a pass and $p$ after a failure, for $0<p<1$. A test that always passes supplies no evidence.

For $q$ categorical outcomes, three actions give $D=q^3$ possible profiles. Four contexts use exactly one, two, three or four distinct profiles in respectively $D$, $7D(D-1)$, $6D(D-1)(D-2)$ and $D(D-1)(D-2)(D-3)$ records. For four independent uniform readings on the unit interval, a single center fits every reading within tolerance $e$ precisely when the range is at most $t=2e$. Its probability is $4t^3-3t^4$ for $0\le t\le1$. This example uses maximum error. The general theorem treats mean loss. [Counts and exact probabilities](../experiments/observer_small_arrays_exact.json)

### Observer constraints

The [flagship manuscript](../paper/ObserverConstraints.tex) specifies an action–context array, how a local observer acquires its representation, and the observed and held-out coordinates. Under an independent product law a disjoint held-out block keeps its original distribution after any event measurable on the observed block. Under a mixture, disjoint row and column blocks may be independent *given the directing kernel* while the observation updates the distribution of that kernel. Predictions about new blocks require a bound on the competitor likelihood and a positive denominator for the conditioning event.

Existence of a witness, counting every witness, and drawing a witness through a calibrated channel give different world likelihoods. Duplicating the encoding of just one state changes a raw witness count. A normalized channel with identical total mass for each original state is invariant under that refinement. The context register has at most 2^B states, while a binary readout table on m actions may contain m2^B further bits.

A small average distortion bounds approximation error. Even one flipped bit can create a new distinct column, so exact cardinality requires zero error or a separate separation condition. A held-out test that refits a new codebook assesses representability. Transfer with a frozen readout needs a test on the same action coordinates and a declared procedure for assigning new contexts. If candidate patches overlap, the union upper bound survives but multiplying survival probabilities requires additional independence.

The seeded [observer experiment](../experiments/v4_observer_constraints_results.json) uses a feasible fitted codebook. Passing certifies that a fit exists; failing a heuristic fit leaves the optimum undetermined. The five classes produced 0 successful fits among 1,500 independent-noise samples, so a conditional sample mean is unavailable. With zero successes, the exact one-sided 95% bound on the success probability is 1−0.05^(1/1500). This implies an information-cost lower bound of 6.217 nats for this fitting procedure. Its held-out reconstruction score chooses the nearest prototype using the outcomes on the probe rows.

### What survives a local observer test

For fixed prior and capacity, with both patch sides growing, subexponential multiplicity in the shorter side, positive prior mass strictly below the distortion threshold, and zero mass exactly on it, the posterior on the directing kernel converges in total variation to the prior restricted to the subthreshold kernels. The proof uses pointwise likelihood convergence followed by dominated convergence. A point mass at the threshold can have intermediate likelihood.

For a square patch with a row-only kernel of the form $W=\delta+X\le 1/2$, the amount of near-threshold row mass determines the success scale. If $P(X\le s)=s^{\alpha+o(1)}$ with $\alpha>0$, the log cost of one passing patch is asymptotic to $(\alpha/2)L\log L$. If $-\log P(X\le s)$ is of order $s^{-\beta}$ with $\beta>0$, the log cost is of order $L^{2(\beta+1)/(\beta+2)}$. Both conclusions include selection over the allowed codebooks. A large family of independent patches has a nontrivial chance of success when the family size compensates that cost. The [observer paper](../paper/ObserverConstraints.tex) gives the finite upper and lower bounds.

### Continuous configuration space

The [continuous model](../paper/ConfigurationStatisticalMechanics.tex) supplies an internal circle, product Haar reference law, candidate kernels, and an observation likelihood. Single-site rotation invariance by itself permits perfectly correlated sites. The energy–entropy comparison therefore depends on the joint law. Agreement of fourth-order scalar expansion coefficients only compares fixed directions near the origin. For a five-state clock, an odd fifth-order term is possible. A sixth-order remainder requires an additional symmetry. Global phase selection and finite-size critical amplitudes require their own estimates.

In the joint critical regime with positive scaled noise v and a uniform prior over Jₙ harmonics, each high label contributes a unit evidence baseline. The summable excess over these baselines gives an exact cutoff at scale √n. A cutoff asymptotic to a positive multiple of √n leaves a positive fraction of posterior mass escaping to arbitrarily high labels. This conclusion uses the product-Haar reference and the critical scaling in the continuous manuscript.

### Geometric and dynamical reconstruction

The [monograph](../paper/TongWorld.tex) develops conditional constructions after specifying a metric, operators, or a variational principle. Permutation invariance of a *fixed* affinity matrix forces all off-diagonal entries to agree. Invariance of a *law* is weaker: uniformly relabeling a fixed ring produces an exchangeable law with the original ring spectrum in every realization. The ring example takes adjacency as input. Low operational rank alone determines neither locality nor a unique scaling limit. A positive reflected cut supplies an inner product after quotienting by its null space. A compatible time semigroup and its continuity require further hypotheses.

## Neutrality under biased permutation labels

For solution-count weighting in the one-parent model, the expected contribution of an activated length-k cycle equals the trace of the k-th power of the mean permutation matrix P. Expected contributions multiply across disjoint active cycles. If J has all entries 1/q, exact neutrality over all finite oriented hosts is equivalent to nilpotence of P−J. It suffices to test one tournament containing a directed Hamiltonian cycle at each size from 3 through q+1. Isolated directed rings supply an alternative series of tests. Under inversion-symmetric label sampling this forces P=J. A nonsymmetric three-state example has (P−J)²=0 and P≠J. See [the criterion and explicit label law](../paper/OrderSelection.tex).

## Finite task example

现在证明的结果是：在一个包含全部候选依赖方向的有限模型里，要求观察者用有限的干预资源完成独立任务，会使条件分布逐渐集中到具有共同依赖顺序的世界。这个顺序由世界本身的关系构造出来。

专著第 7 节给出问题和证明。[主定理的 Lean 源码](../TongWorld/TemporalSelectionMain.lean)连接实际任务、世界计数和后验集中，成功率差距在[任务模型](../TongWorld/TemporalSelectionModel.lean)里直接推导。

## 一个具体例子

想象三个开关 A、B、C，每个只能取 0 或 1。某次任务要求：

- A 与 C 相反。
- B 与 A 相反。
- C 与 B 相反。

前两个条件意味着 B 与 C 相同，第三个条件却要求它们相反。因此没有任何状态能够同时满足全部条件。这与寻找答案的算法有多聪明无关。

观察者可以修改一个局部规则。例如把 A 的规则改为“A 固定为 0”，随后 B 取 1、C 取 0，所有剩余条件就满足了。这里付出的资源是一次局部干预。

如果依赖关系有共同顺序，情况就不同。沿着顺序，先确定没有父节点的变量，再确定依赖它们的变量，每次都能得到一致状态，而且不需要修改规则。

## 模型真正假设了什么

每两个不同变量之间都有一个可能的依赖方向。允许全部方向组合，包括循环，不预先指定全局顺序。这样的图称为 tournament。

每次任务在每个变量处独立选择一个候选父节点和一个二进制符号。方向允许时，变量复制父节点或者取反；方向不允许时，变量取一个规定的常数。任务还独立获得一份干预预算。每次都重新抽取任务和预算。

成功指存在一个预算允许的修改方案以及满足修改后约束的状态。它允许多个解，也允许任何修改策略。这里的预算只支付修改局部规则的费用，不计算寻找解所需的运行时间。

最后要求零预算有正概率，记为 q₀。这个条件确保有些矛盾确实无法靠资源消除。

## 为什么所有循环世界都会受到影响

在 tournament 中，只要不存在共同顺序，就一定有一个有向三角环。固定其中一个环，让这三个变量恰好选择环上的父节点，并且全部选择取反，发生概率是 1/(8n³)。其他变量怎么选都不影响这个环的矛盾。

当这个事件遇到零预算，任何观察者都无法修复。因此每个循环世界的单次成功率都满足

$$
p(G)\leq 1-\frac{q_0}{8n^3}.
$$

有序世界则对所有任务都有 p(G)=1。这就是从任务本身推导出的优势，并没有先把“有序世界更好”写进假设。

## 数量更多的循环世界会不会赢

全部世界共有 2^{n(n−1)/2} 个，有序世界只有 n! 个。证明保留了全部世界的数量。

同一个世界要同时满足 N 份独立任务时，其成功概率是 p(G)^N。N 是约束副本的数量，不是预先存在的物理时间。均匀先验下，有序世界的条件概率满足

$$
P_N(\mathrm{ordered})\geq
\frac{n!}{n!+\left(2^{\binom n2}-n!\right)
\left(1-\frac{q_0}{8n^3}\right)^N}.
$$

固定 n 和预算分布后，这个下界趋于 1。循环世界最初可以多得多，但每个循环世界都有一个由实际矛盾产生的成功率损失。独立任务的乘积最终克服了数量差距。

对每个被选出的有序世界，定义一个变量的秩为指向它的变量数量。这个秩恰好从 0 排到 n−1，并且每条依赖都从小秩指向大秩。所有支持的任务共用这一个顺序。不同世界仍然可以有不同的排序，变量名字没有决定谁必须最先出现。

## 什么改变以后结论仍成立

每个位置的干预价格可以不同，只要都严格为正。各位置的任务分布也可以不同，只要局部选择相互独立，而且每一种选择都有正概率。若每种局部选择的概率至少为 ρ，那么失败概率下界变为 q₀ρ³，后验集中仍成立。

循环世界没有被直接排除。所有变量都选自己作为候选父节点的事件，会让全部规则成为常数。这证明每个世界的单次成功率至少为 n^(−n)，所以任何有限次筛选后，正先验世界仍保留正概率。

反例也完成了形式化。预算每次足够修改所有规则时，每个世界都成功。任务始终只允许复制时，全部变量取 0 就能成功。若预算只抽一次，之后永久沿用，则有一部分观察者永远资源充足，有序世界的条件概率可能始终无法趋近 1。

## 这个结果推进了哪一步

此前的集中公式回答的是“如果某类世界更有优势，它会不会被选择”。现在的定理给出了一个完整例子，说明这个优势如何由具体任务和有限资源产生，并构造了被选择出的共同顺序。

得到的对象是逻辑依赖顺序。要把它变成可以比较时长的物理时钟，还需要过程速率和校准关系。论文后续的时长及几何推导分别说明了这些额外条件。这个有限定理没有把它们当成已经证明的结论。

## Open extensions

### Sparse quenched critical point

For the pure harmonic on uniform simple graphs with $M=\lfloor\gamma n\rfloor$ edges, the continuous manuscript proves that annealed and quenched intensive pressures converge to $-\gamma\log 2$ when $0\le b\le1$ and $\gamma b\le1$. The graph-averaged Gibbs probability of any fixed nonzero amplitude decays exponentially in this region. Susceptibility is bounded for $\gamma b<1$. The Poisson-tree susceptibility diverges at $\gamma b=1$. For $d=\gamma\log(1+b/2)-\log6>0$, a deterministic arc bound and the matched graph average prove that typical graphs give exponentially small Gibbs mass to $m\le r$ whenever $\gamma\log(1+b r^2)<d$. The exact ordered-phase onset between this certified region and the tree threshold, and the full supercritical pressure, remain open. Specify the order of the thermodynamic and small-field limits when testing that claim.

### Endogenous spatial locality and metric dimension

Construct an exchangeable microscopic ensemble in which a typical selected configuration induces a random graph or metric with finite local complexity and a nontrivial scaling limit. Derive adjacency from independently defined relational data. Show that order and locality hold at the level of typical configurations rather than only in an averaged covariance. Localized diffusion maps give a Witten operator using the supplied spin circle. Extending this construction to locality without a pre-given manifold requires a microscopic relation that identifies neighbors among the sites.

### Continuum reflection and Lorentzian dynamics

After a candidate local limit is specified, establish consistent Schwinger functions and a reflection or time translation arising from the limit. Show convergence on positive-time observables, the required Euclidean covariance and regularity, and continuity of reconstructed transfers. Then identify a Lorentzian dynamics and independently derive any proposed stationary action. A finite PSD sandwich is a component of this program. No current result provides the full Osterwalder–Schrader axioms or Einstein dynamics from configuration selection.

### Non-circular empirical discriminators

Calibrate candidate interactions, priors and observer channels on independently defined variables. Use a held-out observable on which distinct ensemble mechanisms disagree, with a falsification criterion set before estimation. Prior equivalence at speed $n$ does not ensure equivalent finite-size predictions. Synthetic model discrimination and empirical tests of physical spacetime are distinct milestones.

## Proof map

The formal notes in [paper/verified](../paper/verified/) contain only statements with Lean support. Their theorem references resolve against the [source inventory](theorem-inventory.json). The longer papers cover a wider research program. The table below separates the two scopes.

### Arithmetic tensor geometry

Let a finite group act transitively on the set of records. An exact unordered merge predicts both possible composition orders from endpoints at a common origin. [RecordMerge](../TongWorld/RecordMerge.lean) proves that under faithfulness this is possible exactly for abelian groups. Its finite uniform experiment gives the sharp noncommutative success bound $13/16$. For the precision problem only the record set must be finite. The acting group may be infinite and different operations may give the same endpoint. [The fixed-order paper](../paper/verified/RecordDenominators.pdf) uses a single product on all triples. Its exponents distinguish two regimes that have the same leading logarithmic cost in the growing cyclic problem.

Fix $N\ge2$ endpoints, $m\ge2$, and write $T_{ijk}=\mathbf 1_{D(i,j)=k}$. The model is $T=Z+mG+E$ with $Z_{ijk}=a_i b_j c_k$, integral $dZ$ and $G$, and $\lVert E\rVert_F\le N\epsilon$. Both minima are attained at every positive tolerance. For $0<\epsilon\le1/3$, constants in the two-sided bounds may depend on the group and modulus.

| Step | Statements and assumptions |
|---|---|
| Exact endpoints | [AbelianRecords](../TongWorld/AbelianRecords.lean) makes the merge rule the addition law on the endpoints. [MergePrecision](../TongWorld/MergePrecision.lean) defines the two minima. [AdditionRecords](../TongWorld/AdditionRecords.lean) specializes the results to any finite abelian group. |
| Obstruction at a common prime | [RecordLower](../TongWorld/RecordLower.lean) gives $d\epsilon^{N-1}\ge1/2$. Suppose $p$ divides $N$ and $m$ but misses $d$. If $d((p+1)N^2\epsilon)^N<1$, [SingularPencil](../TongWorld/SingularPencil.lean) makes two integral residual matrices singular. [PencilResidue](../TongWorld/PencilResidue.lean) and [ShiftPencil](../TongWorld/ShiftPencil.lean) then force a recurrence on every factor modulo $p$. A subgroup of order $p$ makes the correlation vanish, contradicting [GroupPencil](../TongWorld/GroupPencil.lean). |
| Common kernels | If $d(\sqrt N\epsilon)^N<1$, [GridKernel](../TongWorld/GridKernel.lean) forces a primitive common left kernel on each of two flattenings of $dE$. Contracting $T-mG$ against both gives [an identity over the residue ring](../TongWorld/ResidueContraction.lean). For $A=dZ$, [RecordContraction](../TongWorld/RecordContraction.lean) gives $NA_{ij,i+j}\equiv d\pmod m$ and $\gcd(d,m)\mid NA_{ijk}$ everywhere. |
| Exact gcd | Under this inequality [RecordGCD](../TongWorld/RecordGCD.lean) forces $\gcd(N,m)\mid d$ for any feasible denominator. Minimality gives equality of the two gcds with $m$. The unrestricted minimum eventually satisfies the inequality. [AdditionGCD](../TongWorld/AdditionGCD.lean) gives an explicit sufficient threshold for cyclic groups. |
| Prescribed residues | For cyclic groups [ShiftedDigit](../TongWorld/ShiftedDigit.lean) and [ShiftedRepunit](../TongWorld/ShiftedRepunit.lean) replace the denominator $R_N(B)$ by $R_N(B)+h$ for $m\mid h$. [PrescribeGCD](../TongWorld/PrescribeGCD.lean) attains $\gcd(d,M)=\gcd(N,m)$ for any fixed positive multiple $M$ of $m$ while keeping $d\epsilon^{N-1}$ bounded. The [valuation statement](../TongWorld/CyclicValuation.lean) concerns a family of witnesses. |
| Least denominator in a class | [RecordClass](../TongWorld/RecordClass.lean) allows any grid size clearing the product. [ClassExponent](../TongWorld/ClassExponent.lean) proves exponent $N-1$ for $d\equiv r\pmod L$ exactly when $\gcd(N,m,L)\mid r$, with exponent $N$ in all other classes. This covers all $L>0$ for cyclic groups, and $L\mid m$ for arbitrary finite abelian groups. The general noncyclic case for other periods remains open here. |
| Two-label constants | [BinaryRigidity](../TongWorld/BinaryRigidity.lean) uses all eight entries when the squared integral residual is below eleven. [BinaryRounding](../TongWorld/BinaryRounding.lean) rounds the unrestricted minimum to $\pm2$ modulo $m$. [BinaryLeading](../TongWorld/BinaryLeading.lean) gives the constant $\sqrt2$. At even modulus and odd denominator [BinaryOddLower](../TongWorld/BinaryOddLower.lean) gives $\sum(dE)^2\ge3d$. [BinaryCoprimeUpper](../TongWorld/BinaryCoprimeUpper.lean) uses square denominators to match [the limiting constant](../TongWorld/BinaryEvenLeading.lean) $3/4$. Higher orders still lack general sharp constants. |
| Square denominators | With even $m$, [three large minors](../TongWorld/BinaryTriangle.lean) force a square at integral residual energy below $301d/100$. The [remaining corner](../TongWorld/BinaryCorner.lean) costs at least $m^2$ for coprime $d>1$. The [signed construction](../TongWorld/BinaryCoprimeUpper.lean) attains this bound. For $0<m\epsilon\le1/2000$, [the minimum](../TongWorld/BinarySquareBudget.lean) is $a^2$ at the least positive $a\equiv\pm1\pmod m$ with $3a^2+m^2\le4a^4\epsilon^2$. The [examples](../TongWorld/BinaryExamples.lean) include a square congruent to one modulo eight with an inadmissible root. |
| Second-order limits | Fix even $m$. The [largest gap](../TongWorld/BinarySpacing.lean) between admissible roots is $g=\max(2,m-2)$. Each shift strictly between zero and $g$ occurs arbitrarily far out. The [cluster set](../TongWorld/BinaryExcess.lean) of $(\epsilon^2D_{\mathrm{cop}}-3/4)/\epsilon$ is $[0,\sqrt3 g]$. |
| Reciprocal scales | For $\epsilon=1/n$, fix even $m$ and an integer $K\ge\max(2000m,2m^2)$. Let $a_n$ be the [least positive signed residue](../TongWorld/BinaryFirstRoot.lean) with $4a_n^2\ge3n^2$. For $n\ge K$ it underestimates the true root [exactly when](../TongWorld/BinaryExceptions.lean) $3(4a_n^2-3n^2)<4m^2$. At $m=2$ the defect is then one or four. A [Pell recurrence](../TongWorld/BinaryPell.lean) supplies exceptions, and a [norm bound](../TongWorld/BinaryPellGap.lean) separates them. Their [count](../TongWorld/BinaryLogCount.lean) on $(K,X]$ is $\Theta(\log X)$. |
| Variation in the minimum | At $N=m=2$ and $0<m\epsilon\le1/8$, the unrestricted minimum is the least even integer at least $\sqrt2/\epsilon$. [BinaryOscillation](../TongWorld/BinaryOscillation.lean) realizes every positive two-adic valuation of that minimum at arbitrarily small tolerances. |
| One product on every triple | [RecordSpan](../TongWorld/RecordSpan.lean) constructs an integral multiple of each coordinate row from powers of a group matrix. [RecordCongruence](../TongWorld/RecordCongruence.lean) obtains scalar translation of an adjugate column modulo a signed determinant. [SpectralError](../TongWorld/SpectralError.lean) controls the normalized column. [RecordLift](../TongWorld/RecordLift.lean) lifts three factors simultaneously. Removing the trivial eigenvalue gives $d=Nq$ with $\gcd(q,m)=1$ and bounded $d\epsilon^{N-1}$. Keeping all eigenvalues nonzero gives a coprime denominator with bounded $d\epsilon^N$. |
| Fixed-order classification | [RecordDenominators](../TongWorld/RecordDenominators.lean) gives exponent $N-1$ without restriction. [RecordRatio](../TongWorld/RecordRatio.lean) shows the coprime-to-unrestricted ratio is bounded if $\gcd(N,m)=1$ and has order $1/\epsilon$ otherwise. [RecordPrimes](../TongWorld/RecordPrimes.lean) characterizes exactly which divisors of $m$ can be avoided at exponent $N-1$. The stronger gcd identity below records prime powers as well. |
| Explicit finite examples | [RepunitEnergy](../TongWorld/RepunitEnergy.lean) computes the exact error for the cyclic repunit product. [FixedCyclicBounds](../TongWorld/FixedCyclicBounds.lean) proves both sets of constants. [RecordExamples](../TongWorld/RecordExamples.lean) treats the two-point table and a nonfaithful action on the Klein four group. |
| Shared indices | [SharedIndexCuts](../TongWorld/SharedIndexCuts.lean) starts from the agreement of all copies of each index. For a finite cut, flattening rank equals the product of crossing dimensions. The dyadic theorem formalizes the single-cut estimate of [OpenAI, Arithmetic tensor geometry, Section 2](https://github.com/openai/math/blob/main/preprints/Arithmetic-tensor-geometry-December-11-2026/build/main.tex#L432-L518). Credit for that estimate belongs to the source. |
| Simultaneous errors | [ArithmeticRank](../TongWorld/ArithmeticRank.lean) bounds the rank lost to a squared norm error. [ArithmeticMinor](../TongWorld/ArithmeticMinor.lean) gives divisibility of a nonzero minor. [ArithmeticVolume](../TongWorld/ArithmeticVolume.lean) uses the real Gram matrix to bound its determinant. [ArithmeticRobustRank](../TongWorld/ArithmeticRobustRank.lean) and [ArithmeticBlocks](../TongWorld/ArithmeticBlocks.lean) combine them for any integer modulus $m>1$ and denominator $d>0$. |
| Actual merge output | [RobustMerge](../TongWorld/RobustMerge.lean) takes a single triangle network whose contracted output has common denominator $d$. For $2^n$ records and wire alphabet sizes $2^x,2^y,2^z$ with integer exponents, relative Frobenius error at most $1/3$, $m\ge16$ and $d^4\le m$, all three pair sums are at least $n$. Consequently $2(x+y+z)\ge3n$. The integral correction by multiples of $m$ is unbounded. These sufficient constants have no optimality claim. |
| A rank budget on one cut | [CutReplication](../TongWorld/CutReplication.lean) transfers feasibility in both directions between a shared-index cut and the identity of size $N$ equal to the crossing dimension. With rank at most $R$, [CutBudget](../TongWorld/CutBudget.lean) gives $R\log d\ge(N-R)\log(1/\epsilon)-R/2$. [ShortRadix](../TongWorld/ShortRadix.lean) uses $B^K-1$ coprime to $m$ for $N\le R(K+1)$. |
| Leading constant at every fixed rank | Let $s=N-R$, $1\le R<N$, $q=\min(R,s)$, $x=(\sqrt{s/N}/\epsilon)^{1/q}$ and $C=1+(1+s)m\,s!$. For $x\ge1$, [CutAsymptotics](../TongWorld/CutAsymptotics.lean) gives $x^s\le d_*\le(x+C)^s$ under either coprimality convention. Thus $d_*\sim x^s$ for fixed dimensions and modulus. [CutSharpLower](../TongWorld/CutSharpLower.lean) combines integral and determinant bounds on the residual. [CutSharpUpper](../TongWorld/CutSharpUpper.lean) allocates [cyclic intervals](../TongWorld/CutSlots.lean) of pairwise coprime factors, then [lifts two factors separately](../TongWorld/CutCRT.lean). [Nilsson, Theorem 9](https://certxiv.org/pdf/certxiv:2612.00081v1.pdf#page=6) already implies the fixed-parameter leading term for $s\le R$. See also the triangular construction in his Section 6.2. |
| One tensor for all cuts | [TensorBudget](../TongWorld/TensorBudget.lean) and [TensorAsymptotics](../TongWorld/TensorAsymptotics.lean) use one common output, denominator, correction and residual. For an indicator of $N$ words, [TensorCRT](../TongWorld/TensorCRT.lean) lifts each mode factor and each coefficient separately, giving the upper bound $(x+C)^s$ under CP rank at most $R$. If one cut distinguishes all words from either side, the lower bound $x^s$ holds even for rank constraints on all flattenings. [TensorShared](../TongWorld/TensorShared.lean) identifies the shared-index case when one cut crosses every support. |
| Exact rounding | Put $u=\sqrt{s/N}/\epsilon$, with $1\le s=N-R\le R$ and $u\ge (2s+1)m$. [MatrixRounding](../TongWorld/MatrixRounding.lean) takes the least integer $d\ge u$ congruent to $0,\pm1$ modulo $m$, deleting zero if coprimality is required. These matrix equality classes are due to [Nilsson, Theorem 9](https://certxiv.org/pdf/certxiv:2612.00081v1.pdf#page=6). [TensorSplice](../TongWorld/TensorSplice.lean) localizes the error to the occupied block of each separating cut. When two such blocks intersect only on the support, [TensorRounding](../TongWorld/TensorRounding.lean) excludes the zero class even for unrestricted denominators. [AlignedGap](../TongWorld/AlignedGap.lean) gives the one-unit gap between the identity and the three-way diagonal at *every* positive multiple of $m$, with no precision threshold. |
| Optimal two-cut threshold | Assume $1\le s=N-R\le R$, $m\ge2$ and a constraint admitting every CP output of rank at most $R$. With one constrained separating cut, [TensorVarying](../TongWorld/TensorVarying.lean) proves $u\le D<u+m$ and $D/u\to1$ for varying data whenever $m/u\to0$. With two such cuts whose occupied blocks meet only on the support, [DoubleEnergy](../TongWorld/DoubleEnergy.lean) gives squared grid error at least $2s$ outside the signed classes. Hence the first signed integer above or equal to $u$ is optimal for $u\ge3m/\sqrt2$. [SharpRounding](../TongWorld/SharpRounding.lean) shows no smaller uniform coefficient works, already at $N=3,R=2$ for the three-way diagonal. [RoundingExamples](../TongWorld/RoundingExamples.lean) verifies $2$ versus $3$ at modulus two, and a true minimum of $749$ versus the signed budget $764$ at modulus $255$. |
| Single-cut rounding | If $m$ divides none of $d,d-1,d+1$, [ResidualGap](../TongWorld/ResidualGap.lean) gives $\lVert dE\rVert_F^2\ge2s$ even when $\gcd(m,d)>1$. [SingleRounding](../TongWorld/SingleRounding.lean) proves exact rounding for $u>(3m-2)/\sqrt 2$ when $1\le s\le R$. [MatrixThreshold](../TongWorld/MatrixThreshold.lean) shows the uniform coefficient $3/\sqrt2$ is optimal. For $N=3,R=2$, [ThreeLevels](../TongWorld/ThreeLevels.lean) classifies the second level by five quadratic divisibilities. [ThreePrecision](../TongWorld/ThreePrecision.lean) covers every tolerance for moduli 5 and 7. |
| Three or more independent cuts | Here $P$ admits every output of CP rank at most $R$ and enforces rank at most $R$ on the indicated separating cuts. Their occupied blocks intersect pairwise exactly in the target support. [BlockCosts](../TongWorld/BlockCosts.lean) and [MixedLevels](../TongWorld/MixedLevels.lean) treat the next energy ranges. For $1\le s\le R$ and $m\ge3$ a prime power, [TripleRounding](../TongWorld/TripleRounding.lean) gives signed rounding when $u>(m-2)/2$ with three cuts. The endpoint fails for every odd prime power $m\ge5$. For primes $m\ge5$, [PrimeLarge](../TongWorld/PrimeLarge.lean) needs only two cuts. |
| All tolerances | With the same assumptions on $P$ and $s$, let $m\ge5$ be a prime power. [PowerProfile](../TongWorld/PowerProfile.lean) assumes $K\ge\lceil m/2\rceil^2$. For primes [PrimeProfile](../TongWorld/PrimeProfile.lean) only needs $2K\ge\lfloor m/2\rfloor^2$. Below or at $u=1$ take one. In $1<u\le m-1$ take $\lceil mu/(u+1)\rceil$ and advance one if it shares a factor with $m$. Above $m-1$ use signed rounding. Both denominator conventions agree. |
| Sharp fixed-denominator tests | For $m=p^a$ let $b=p^{a+v_p(d)}$ and let $q$ be the distance of $d$ to $b\mathbb Z$. [PowerFixed](../TongWorld/PowerFixed.lean) gives feasibility exactly when $d^2\epsilon^2N\ge sq^2$ for $K\ge q^2$. For prime $m$ and coprime $d$, [PrimeGap](../TongWorld/PrimeGap.lean) needs $2K\ge q^2$. On $K$ specified mode cuts among $K+1$ coordinates with $N=3Ks$, [SlotPower](../TongWorld/SlotPower.lean) gives the threshold $s\min(m^2,K)$ for $d=m$. [SlotPrime](../TongWorld/SlotPrime.lean) gives $s\min(q^2,2K)$ for coprime $d$ passing the three-label quadratic test over a prime. These examples address fixed denominators. |
| All mode ranks versus all cuts | [CoordinateGap](../TongWorld/CoordinateGap.lean) uses all $K$ modes of the same diagonal, with $N=3K$, $R=N-1$ and $\epsilon=\sqrt{2/3}/d$. For $p$ prime, $5\le d\le p/2$, $p\mid d^2+1$ and $K=\lfloor(d^2-1)/2\rfloor$, the mode minimum is $d$. The all-cut and CP minima are both $\lceil pu/(u+1)\rceil>p/2$. [CoordinateRatio](../TongWorld/CoordinateRatio.lean) makes the ratio arbitrarily large at arbitrarily small positive tolerance as $p$ and the dimensions vary. [RootSurplus](../TongWorld/RootSurplus.lean) formalizes the classical prime-factor input. See [Markow](https://www.mathnet.ru/eng/im4224) and [Merikoski, Theorem 1](https://ems.press/content/serial-article-files/32832#page=1). |
| A logarithmic number of coordinates | [HighPrecision](../TongWorld/HighPrecision.lean) picks a prime $p$, a denominator $d$ and a tolerance working for every $2\lfloor\log_2 p\rfloor+1\le K\le d$. Given $M,H\in\mathbb N$, one has $u>H$, $H\epsilon<1$, $D_{\rm mode}=d$, $D_{\rm all}=D_{\rm CP}>Md$ and $H/(H+1)<D_{\rm all}/p<1$. [RootMinimum](../TongWorld/RootMinimum.lean) excludes smaller denominators $j<d$ by $W(j)<\min(j^2,2K)$. [LinearWindow](../TongWorld/LinearWindow.lean) supplies enough independent bipartitions throughout this interval. |
| Exact arithmetic search | The [second arithmetic paper](../paper/verified/ExactDenominators.pdf) gives the fixed-$d$ criterion in [CapacityReduction](../TongWorld/CapacityReduction.lean) for $K\ge d^2$ or $K>d^2\epsilon^2N$, with $R\le N$. The coefficient vector lies in $\{0,\dots,2d\}^N$ and at most $R$ entries are nonzero modulo each prime power dividing $md$. [CapacityMinimum](../TongWorld/CapacityMinimum.lean) reduces the minimum for $1\le s\le R$ to the first signed denominator and candidates up to $3m-2$ when $K\ge\min\{(3m-2)^2,\max\{(m-2)^2,4s\}\}$. [RationalMinimum](../TongWorld/RationalMinimum.lean) proves the integer algorithm for positive rational $\epsilon^2$. [ManyDiagonal](../TongWorld/ManyDiagonal.lean) supplies $2^r-1$ independent blocks on a diagonal with $r+1$ coordinates. |
| Sharp regimes | Put $X=\max(m,1/\epsilon)$ with $m\ge2$ arbitrary and $\epsilon\to0^+$. For $N=R(K+1)$ with $R,K\ge1$, [CutPrecision](../TongWorld/CutPrecision.lean) proves $\log d_*\sim K\log X$, including fixed dimensions. For $1\le R=o(N)$, $N\to\infty$, [CutSublinear](../TongWorld/CutSublinear.lean) proves $R\log d_*\sim N\log X$. Both allow coprimality. [Nilsson, §5, p. 5](https://certxiv.org/pdf/certxiv:2612.00081v1.pdf#page=5) gives earlier disjoint chains and two coprime examples of size two. |
| Grid units | [ArithmeticCuts](../TongWorld/ArithmeticCuts.lean) and [ArithmeticMerge](../TongWorld/ArithmeticMerge.lean) charge $\sum F^2$ for a residual $\delta F$ with integer $F$. The finite sum bound adds interface dimensions over networks. The integer bit rounding concerns a single network. |
| Cyclic addition | [CyclicDecoder](../TongWorld/CyclicDecoder.lean) identifies addition modulo $N$ with an endpoint decoder. [PrecisionLower](../TongWorld/PrecisionLower.lean) constrains any single real product for a Latin target. [CyclicEnergy](../TongWorld/CyclicEnergy.lean) sums the geometric residual. [CyclicPrecision](../TongWorld/CyclicPrecision.lean) proves that one product with denominator $m^N-1$ fits all slices at relative error $1/(m-1)$. |
| Arbitrarily small tolerances | On a slice of small energy, [ResidualMinor](../TongWorld/ResidualMinor.lean) produces a minor of the error itself of order at least $N-1$ and absolute determinant at least $1/d$. [ResidualVolume](../TongWorld/ResidualVolume.lean) and [ToleranceLower](../TongWorld/ToleranceLower.lean) give $\log d\ge (N-1)\log(1/\epsilon)-1/2$ for Latin squares of order $N\ge2$ and $0<\epsilon<1$. [CyclicRadix](../TongWorld/CyclicRadix.lean) chooses a suitable multiple of $m$ for each positive tolerance. [CyclicTolerance](../TongWorld/CyclicTolerance.lean) proves that $\log d_*/(N\log\max\{m,1/\epsilon\})\to1$ for cyclic addition as $N\to\infty$ and $\epsilon\to0$ through positive values. The integer modulus may follow any sequence with $m\ge2$, including a constant. Requiring coprimality leaves the limit unchanged. |
| Entrywise rounding | Under strict error below $1/2$ in each entry, [IntegralOuter](../TongWorld/IntegralOuter.lean) factors the integer numerator. [ResidueCapacity](../TongWorld/ResidueCapacity.lean) bounds the number of residue tables achievable with any positive denominator at most $D$ by $D(Dm)^{3N}$. [UniversalPacking](../TongWorld/UniversalPacking.lean) fits every table using the coprime denominator $(5m)^{N^2}-1$. For $m\ge2$ and $N\ge4$, [UniversalPrecision](../TongWorld/UniversalPrecision.lean) bounds the fraction fitting $D=m^{\lfloor N^2/6\rfloor}$ by $m^{-\lfloor N^3/4\rfloor}$. [CyclicGrid](../TongWorld/CyclicGrid.lean) places cyclic addition in this class for $N\ge12$. This comparison uses the same entrywise criterion on both sides. |
| Loss of precision | [ArithmeticDegeneration](../TongWorld/ArithmeticDegeneration.lean) gives a binary witness. [ArithmeticPacking](../TongWorld/ArithmeticPacking.lean) constructs a single product for every finite integer three-index table, with squared physical error tending to zero after modular correction. Its growing denominators share factors with the modulus. |
| Inverse problem | [InverseCuts](../TongWorld/InverseCuts.lean) gives a reciprocal minimum-price ultrametric and a separate optimizer for each pair. [JointCuts](../TongWorld/JointCuts.lean) bounds the fraction simultaneously attainable by all pairs by $\lfloor n^2/4\rfloor/\binom n2$ for $n\ge2$. Uniform balanced cuts attain it at unit prices. This finite optimization assumes a supplied cut family. |

The cyclic result joins the single-cut estimate with a cyclic radix construction. [Nilsson](https://certxiv.org/abs/certxiv:2612.00081/rank-with-unrestricted-divisible-errors) studies denominator bounds and coprime examples for matrices. [Harvey, van der Hoeven and Lecerf](https://arxiv.org/abs/1407.3360) use cyclic Kronecker substitution for convolution. The precision law above concerns one shared triple of real vectors for all shifts. No bound is imposed on the size of the divisible correction.

[Nilsson on simultaneous cuts](https://certxiv.org/abs/certxiv:2612.00078/simultaneous-tensor-cuts-through-logarithmic-order) gives finite bounds for tree cuts and a converse for families satisfying a rectangle condition, then studies repeated copies at fixed accuracy. The common tensor result here optimizes a denominator at fixed modulus and vanishing tolerance. It leaves open the matching lower bound for supports without a separating cut.

The finite reduction uses the prime-power obstruction for a diagonal congruence class, a special case of [Nilsson, Lemma 8](https://certxiv.org/abs/certxiv:2612.00081/rank-with-unrestricted-divisible-errors), and lifts factors by the Chinese remainder theorem as in [Huang, Theorem A.16](https://huang-wanhong.com/pdfs/huang2026_g8s5p_npd88.pdf#page=81). [FamilyAverage](../TongWorld/FamilyAverage.lean) and [RowReplacement](../TongWorld/RowReplacement.lean) explain why a common tensor solution yields bounded diagonal data without increasing total energy. [SlotPower](../TongWorld/SlotPower.lean) shows the $d^2$ bound cannot be uniformly lowered at a fixed prime-power $d=m$. The sufficient counts for the minimum across all precisions may admit improvements. A general closed formula at every precision with fewer cuts and arbitrary composite modulus remains open here.

The multiple-network spectral comparison, Gaussian cut representation and adelic consequences of the source paper are outside this formalization. The graph of a merge and the tensor that copies one record are different tensors.

### Tournament window

[SourceDecomposition](../TongWorld/SourceDecomposition.lean) separates the first strong component of each labelled tournament. [ParentFactorization](../TongWorld/ParentFactorization.lean) keeps all $n$ parent choices inside every block. [SmallComponents](../TongWorld/SmallComponents.lean) and [ModularEnumeration](../TongWorld/ModularEnumeration.lean) supply the normalized weights and exact class numerators. [StrongComponentTail](../TongWorld/StrongComponentTail.lean) bounds the total weight of the larger components with the full triangle count. [RenewalTransfer](../TongWorld/RenewalTransfer.lean) then applies to the actual labelled recurrence in [TournamentWindow](../TongWorld/TournamentWindow.lean).

[TournamentPosterior](../TongWorld/TournamentPosterior.lean) identifies the acyclic event with the zero class. [SignedTournamentWindow](../TongWorld/SignedTournamentWindow.lean) proves equivalence with the zero-repair Boolean trial. [TournamentTV](../TongWorld/TournamentTV.lean) handles counts on the entire sample space. [MovingWindow](../TongWorld/MovingWindow.lean) and [BurnsideDrift](../TongWorld/BurnsideDrift.lean) verify the offset shift $-\ell M_2/(2H)$ for first-order calibration when $\epsilon_n\log n\to\ell$.

[MarkedEnumeration](../TongWorld/MarkedEnumeration.lean) counts trimer placements in the strong component order. [TrimerIdentity](../TongWorld/TrimerIdentity.lean) identifies the number of marks with the count of three-vertex strong components in every tournament. [MarkedProcess](../TongWorld/MarkedProcess.lean) proves the Laplace functional limit. [IntervalProbabilities](../TongWorld/IntervalProbabilities.lean) proves total variation convergence of the joint counts for each fixed finite family of disjoint intervals $(l_j,r_j]\subseteq[0,1]$. The limits are independent Poisson variables of means $e^{-t}(r_j-l_j)/3$. These results allow size-dependent recording probabilities with strictly positive contrast and the corresponding rescaled number of episodes.

### Records and local geometry

[LazyOrbitMixing](../TongWorld/LazyOrbitMixing.lean) proves a mixing bound for the lazy orbit walk. [PairOrbitWalk](../TongWorld/PairOrbitWalk.lean) specializes the walk to simultaneous actions on two endpoints. [WalkRejection](../TongWorld/WalkRejection.lean) and [WalkProtocol](../TongWorld/WalkProtocol.lean) identify the first-hit law and bound the expected work. [RecordTest](../TongWorld/RecordTest.lean) transfers the joint error through conditioning. With a uniform prior on reachable tuples, [ReachableSelection](../TongWorld/ReachableSelection.lean) bounds the posterior mass of noncommuting tuples by $1/n$ after $\lceil 10dn\log n\rceil$ successful rounds, for $d\ge1$ and $n\ge2$.

[RecordQuotient](../TongWorld/RecordQuotient.lean) counts the $(n-1)!$ origin-preserving labellings per index-$n$ kernel. [SelectedKernels](../TongWorld/SelectedKernels.lean) transfers the posterior to a uniform kernel conditional on commutation. [KernelIncidence](../TongWorld/KernelIncidence.lean) and [ShortRelations](../TongWorld/ShortRelations.lean) bound the probability of a nonzero relation of length at most $R$ by $(3R)^d/n$.

[SelectedGeometry](../TongWorld/SelectedGeometry.lean) gives a single posterior event with failure probability at most $(1+(12r)^d)/n$. On this event the radius-$r$ charts at all centres preserve ambient distances and button labels and admit the local clock for $r>0$. For fixed $d$ the event has probability tending to one if $r^d/n\to0$. [ContinuumBall](../TongWorld/ContinuumBall.lean) gives a $d/r$ net in the unit $\ell^1$ ball and a limiting count divided by $r^d$ of $2^d/d!$ as $r\to\infty$.

### Selection on overlapping arrays

[ObserverPopulationSelection](../TongWorld/ObserverPopulationSelection.lean) starts from independent row, column and cell inputs conditional on a common directing parameter. The events may use overlapping injections into the training coordinates. The test is optimized anew on fresh inputs. For nonempty compact metric predictions, a bounded jointly measurable loss continuous in the prediction for each outcome, and a fixed finite nonempty label set, the mean empirical optimum converges to the infimum over measurable population codes.

[BoundedDifferences](../TongWorld/BoundedDifferences.lean) and [ObserverSample](../TongWorld/ObserverSample.lean) give concentration under the product law. [ObserverCellERM](../TongWorld/ObserverCellERM.lean) controls fitting cell noise. [ObserverRectangle](../TongWorld/ObserverRectangle.lean), [ObserverStep](../TongWorld/ObserverStep.lean) and [ObserverStepFrequency](../TongWorld/ObserverStepFrequency.lean) reduce the finite case to a rectangular partition with explicit errors in [ObserverPopulationApprox](../TongWorld/ObserverPopulationApprox.lean). [ObserverReadoutContinuous](../TongWorld/ObserverReadoutContinuous.lean) removes the need for a common continuity modulus by averaging the oscillation of the loss.

With $\log M=o(\min(r,c))$, prior mass below threshold and no boundary atom, the posterior converges in total variation to the prior conditioned on subthreshold population risk. [ObserverConditioning](../TongWorld/ObserverConditioning.lean) evaluates the joint conditional law. [ObserverTV](../TongWorld/ObserverTV.lean) identifies an event attaining half the density distance and [ObserverEventLimit](../TongWorld/ObserverEventLimit.lean) proves uniform convergence over all measurable parameter events. The probability of failure on a fresh test tends to zero when both test dimensions diverge. [ObserverNoiseFloor](../TongWorld/ObserverNoiseFloor.lean) gives a different regime. With a loss floor $\eta$ and rounding error $\xi<\eta-\delta$, the probability of any pass tends to zero even if $\log M/(rc)$ tends to a positive constant below $2(\eta-\delta-\xi)^2$. For a common continuity modulus over observations one can take any limiting rate below $2(\eta-\delta)^2$ by choosing a sufficiently fine fixed grid.

### Pressure and harmonic selection

The [circle proof note](../paper/verified/SparsePressure.pdf) treats two sampling laws. For $M=\lfloor\gamma n\rfloor$ and $0\le b\le1$, [OrderedPressure](../TongWorld/OrderedPressure.lean) bounds the shifted partition function between $e^{nP}/(1+b)$ and $ne^{1+\gamma b}e^{nP}$, where $P$ is the supremum of the log reward minus the circle rate function. [SparseMatched](../TongWorld/SparseMatched.lean) shows that switching to a uniform simple graph with $M$ edges costs between zero and $4\gamma(1+2\gamma)$ in log annealed evidence when $n\ge4(1+2\gamma)$. The unshifted limiting annealed pressure is $P-\gamma\log2$.

For $\gamma b\le1$, [SparsePressure](../TongWorld/SparsePressure.lean) gives the same quenched pressure in expectation and almost surely under any coupling of uniform graph draws. [SparseGibbs](../TongWorld/SparseGibbs.lean) proves an exponential amplitude tail and bounds the susceptibility by $4/(1-\gamma b)^2$ for $\gamma b<1$. These statements include $b=1$. The quenched pressure above the tree threshold remains separate.

For ordered independent comparisons with $\gamma>1$, [OrderedConcentration](../TongWorld/OrderedConcentration.lean) supplies the concentration hypothesis in the joint noise and size limits. Put $H_n=Z_{n,M}(\exp(-\sigma_n^2))$ for the shifted evidence of the first harmonic. As $\sigma_n\to0$ and $J_n\to\infty$, [CenteredCutoff](../TongWorld/CenteredCutoff.lean) proves convergence of the odds against the first harmonic after subtracting $J_n/H_n$. The limit is a theta series if $n\sigma_n^2$ tends to a finite positive value, and zero if it diverges. This holds for every growth rate of $J_n$, even if $J_n/H_n$ oscillates. [CutoffPosterior](../TongWorld/CutoffPosterior.lean) transfers this to posterior mass. [SharpCutoff](../TongWorld/SharpCutoff.lean) includes the vanishing-noise-scale regime and proves the criterion for posterior mass tending to one. The joint critical window in which the density itself tends to one is a different question.

### Other formalization work

[LawSelectionExtension](../TongWorld/LawSelectionExtension.lean) classifies equality for finite normalized mixtures of the prescribed distinct positive harmonics. The critical empirical fluctuation law still requires a derivation from the product Haar measure. The continuous and empirical research questions above remain open.

## Reading the verification results

| Result | Assumptions that carry the conclusion | Check |
| --- | --- | --- |
| Posterior selection of compressible held-out blocks | Shared directing kernel, disjoint row and column sets, positive observation probability. The total-variation limit also excludes prior mass exactly at the threshold. | [Population and selection theorems](../TongWorld/ObserverPopulationSelection.lean) · [Proof note](../paper/verified/ObserverSelection.pdf). |
| Noisy tournament window | Uniform labelled tournaments, independent episodes, and a recording channel that reports genuine success more often than failure. | The [power comparison](../TongWorld/FallibleRecords.lean) bounds the unnormalized sums directly. [NoisyTournamentWindow](../TongWorld/NoisyTournamentWindow.lean) gives both the rescaled limit and preservation of the prior for equal positive reporting probabilities. |
| Growing harmonic cutoff at criticality | Product Haar law, uniform prior over harmonics up to the cutoff, and the joint temperature and noise scaling stated in the proposition. | The [statistical mechanics paper](../paper/ConfigurationStatisticalMechanics.tex) bounds the entire mode sum after subtracting the uninformative unit contribution per mode. This gives the crossover at a cutoff of order the square root of system size. |
| Recovering a graph from a heat response | Known diffusion time, combinatorial Laplacian, and specified probes. | The path with edge weights 3,3 and the triangle with weights 1,1,4 both have spectrum 0,3,9. The [monograph](../paper/TongWorld.tex) distinguishes the trace from the fully labelled heat matrix. |

The initial independent review of the four drafts identified conditional versus marginal independence, a gap in the empirical-limit proof, a false covering implication for all columns, and a conflation of refitting and prediction. The observer paper now specifies the latent model, proves the limit by rectangular step approximation, bounds the exceptional column fraction, and gives a one-prototype prediction counterexample. Machine verification covers the declarations listed in the [inventory](theorem-inventory.json). A declaration that assumes probability bounds verifies only the subsequent implication. The [build receipt](verification/current-build.json) identifies the source and PDF hashes.

A separate [exact-control suite](../scripts/run_observer_controls.py) records twelve controls, including shared versus independently redrawn kernels, overlapping patches, calibrated probes and zero-shot transfer. Its [seeded results](../experiments/observer_constraints_results.json) were rerun locally and matched the Gemini-supplied numerical output to floating-point tolerance. The support enumeration, grid sizes and comparison solver are recorded with the experiment. [Exact finite-size survival figure](../paper/figures/fig_obs_two_scale_and_phases.pdf) · [Transfer controls](../paper/figures/fig_obs_controls_and_transfer.pdf) · [Gibbs and geometry controls](../paper/figures/fig_obs_gibbs_and_geometry.pdf)

## Third-party proof provenance

The paths below are relative to [the third-party source directory](../TongWorld/ThirdParty/).

`BirkhoffErgodic.lean` adapts the complete real-valued ergodic-case pointwise proof from [Atlas](https://github.com/Deicyde/atlas-lean/blob/035e1808ca0c8983682b74153a02628d616d77ce/MathlibExt/Dynamics/Ergodic/Birkhoff.lean), revision `035e1808ca0c8983682b74153a02628d616d77ce`. Its original source SHA-256, toolchain, and adaptation status are recorded in `Atlas-source.json`. The Meta copyright header is retained. `Atlas-LICENSE` preserves the entire supplied license, including its prefatory notice and Apache 2.0 text. This adaptation is used for mathematical application and theorem checking. It includes proof terms checked by Lean/mathlib 4.19.0; it does not introduce an axiom or trust an external certificate. The adapted proof uses Hopf's maximal inequality and ergodicity to prove almost-sure convergence to the integral. The API port is isolated in `TongWorld.ErgodicProof`.

`BoundedSpectralMeasure.lean` adapts the complete bounded self-adjoint spectral multiplication proof from the same Atlas revision (`MathlibExt/Analysis/InnerProductSpace/BoundedSelfAdjointSpectral.lean`). It constructs scalar spectral measures, cyclic L² realizations, and a global unitary from a maximal orthogonal cyclic family. The original copyright header and full license are retained; `Atlas-source.json` records the source hash. `DenseIsometryExtension.lean` supplies a proved compatibility construction for the pinned mathlib API. The port compiled on Lean/mathlib 4.19.0; the final integrated axiom report records its transitive proof dependencies.

`LatticeWalkKernel.lean` ports the dependency closure of the simple nearest-neighbor lattice kernel bound from [Lattice-Probability](https://github.com/nitromannitol/Lattice-Probability/tree/6dae8322ce1ae5750cac7058fd58bc3afb20d932), revision `6dae8322ce1ae5750cac7058fd58bc3afb20d932`. Copyright 2026 Ahmed Bou-Rabee. The complete supplied Apache 2.0 license and attribution notice are retained in `LatticeProbability-LICENSE` and `LatticeProbability-NOTICE`. `LatticeProbability-source.json` records each original file's SHA-256. The source modules are combined in dependency order and isolated in `TongWorld.LatticeWalk`; auxiliary theorems are made private. `LatticeWalkRecurrence.lean` additionally ports the exact planar path-count proof, while `LatticeWalkAsymptotics.lean` ports the selected diagonal lower-bound proof and its support declarations. `LatticeWalkTransience.lean` supplies the finite-word probability interpretation and summability consequences. These four modules compiled on the pinned Lean/mathlib 4.19.0 toolchain; the axiom audit of their public load-bearing theorems contains only the standard `propext`, `Classical.choice`, and `Quot.sound` axioms. Exact adapted source hashes and the retained audit path are recorded in `LatticeProbability-source.json`.

Both upstream projects use newer Lean versions. The upstream repository's claims of verification are discovery evidence only; the adapted source must be checked against this repository's pinned toolchain. No upstream cache or theorem-summary claim substitutes for that check.

## Exact one-bit check

For a binary array with three actions and four contexts, a one-bit context label fits exactly when there are at most two distinct columns. Among the 4096 equally likely arrays there are eight single-profile arrays and 28 pairs of distinct profiles, each admitting 14 assignments using both profiles. Thus an i.i.d. fair block passes at zero tolerance with probability 400/4096 = 25/256. A disjoint i.i.d. block retains that probability after observing a pass. [The exhaustive check](../scripts/check_observer_small_arrays.py) also verifies the subgrid inequality on every table and counts exact register wirings including unused readouts. [Exact counts](../experiments/observer_small_arrays_exact.json)
