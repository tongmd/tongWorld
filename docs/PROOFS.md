# Proof notes and Lean sources

[Project home](../README.md) · [Research notes](RESEARCH_NOTES.md)

Eight self-contained notes give mathematical arguments and the Lean declarations behind each step. The [longer manuscripts](EXAMPLES.md#papers-and-formalization) also discuss open problems, numerical evidence and arguments outside the formal library.

[Proof dependencies, assumptions and remaining questions](RESEARCH_NOTES.md#proof-map) · [All public declarations](theorem-inventory.json)

[Selection and reconstruction](#selection-and-reconstruction) · [Arithmetic tensor geometry](#arithmetic-tensor-geometry) · [Verification scope](#verification-scope)

## Selection and reconstruction

### What does a good fit on one of many overlapping arrays imply for a fresh array?

[Selection by Optimal Prediction on Overlapping Arrays](../paper/verified/ObserverSelection.pdf) · [TeX](../paper/verified/ObserverSelection.tex)

[Population limit and selection](../TongWorld/ObserverPopulationSelection.lean) · [Noise floor](../TongWorld/ObserverNoiseFloor.lean)

### How many three-vertex cycles survive as components, and where do they occur?

[A Poisson Window for Three-Vertex Components in Labelled Tournaments](../paper/verified/TournamentWindow.pdf) · [TeX](../paper/verified/TournamentWindow.tex)

[Actual trimer count](../TongWorld/TournamentTV.lean) · [Locations](../TongWorld/IntervalProbabilities.lean) · [Calibration drift](../TongWorld/BurnsideDrift.lean)

### When do repeated endpoint tests select a common local lattice at every state?

[Local Lattice Geometry from Repeated Endpoint Tests](../paper/verified/RecordGeometry.pdf) · [TeX](../paper/verified/RecordGeometry.tex)

[Walk protocol](../TongWorld/WalkProtocol.lean) · [Short relations](../TongWorld/ShortRelations.lean) · [Posterior geometry](../TongWorld/SelectedGeometry.lean)

### When do sparse graph pressures agree? How many competing harmonics can the first mode withstand?

[Sparse Graph Pressure and Harmonic Selection on the Circle](../paper/verified/SparsePressure.pdf) · [TeX](../paper/verified/SparsePressure.tex)

[Annealed comparison](../TongWorld/SparseMatched.lean) · [Quenched limits](../TongWorld/SparsePressure.lean) · [Subgraph bound](../TongWorld/SparseArc.lean) · [Harmonic cutoff](../TongWorld/SharpCutoff.lean)

## Arithmetic tensor geometry

[Detailed results, examples and formulas](ARITHMETIC.md)

### Can denominator tests recover a finite abelian group?

[Denominator Exponents for Finite Abelian Addition under Divisible Errors](../paper/verified/RecordDenominators.pdf) · [TeX](../paper/verified/RecordDenominators.tex)

[Addition](../TongWorld/AdditionRecords.lean) · [Endpoint rules](../TongWorld/RecordDenominators.lean) · [Gcd](../TongWorld/RecordGCD.lean) · [All residues](../TongWorld/TorsionExponent.lean) · [Reconstruction](../TongWorld/GridDecision.lean) · [Two labels](../TongWorld/BinaryEvenLeading.lean)

### How much does a sum of real products save on an addition table?

[Arithmetic Approximation of Addition Tensors at Prescribed CP Rank](../paper/verified/RankBudgets.pdf) · [TeX](../paper/verified/RankBudgets.tex)

**Cyclic tables**

[All cyclic ranks](../TongWorld/WindowAll.lean) · [Finite test](../TongWorld/WindowSearch.lean) · [Prescribed classes](../TongWorld/ResidueClass.lean) · [Unit denominators](../TongWorld/BlockGap.lean) · [Fixed rank](../TongWorld/AxesClasses.lean)

**Residue classes and examples**

[Partial valuations](../TongWorld/SeedClass.lean) · [Rounded formula](../TongWorld/SplitLevel.lean) · [Seven labels in a class](../TongWorld/TriSeven.lean) · [Eight labels](../TongWorld/FourEight.lean)

**Group structure and rank**

[Abelian factors](../TongWorld/BlockRank.lean) · [Odd primes](../TongWorld/ResiduePower.lean) · [Prime orders](../TongWorld/WindowReturns.lean) · [Divisor ranks](../TongWorld/MultiExponent.lean) · [High ranks](../TongWorld/DeficitExponent.lean)

**Special cases**

[Five labels](../TongWorld/FiveExponent.lean) · [Prime cycles](../TongWorld/PrimeSlices.lean) · [Two products](../TongWorld/OddExponent.lean) · [Seven labels](../TongWorld/SevenExponent.lean) · [Endpoint rules](../TongWorld/MultiRecords.lean)

### How much can the denominator grow when every bipartition is constrained?

[Exact Denominators for Simultaneous Tensor Cuts under Divisible Errors](../paper/verified/ExactDenominators.pdf) · [TeX](../paper/verified/ExactDenominators.tex)

[Unbounded ratio](../TongWorld/HighPrecision.lean) · [Example](../TongWorld/CoordinateGap.lean) · [Prime powers](../TongWorld/PowerProfile.lean) · [Integer algorithm](../TongWorld/RationalMinimum.lean)

### How much precision does cyclic addition need? When can one approximation meet every cut budget?

[Denominator Costs for Cyclic Addition and Low-Rank Cuts under Divisible Errors](../paper/verified/ArithmeticMerge.pdf) · [TeX](../paper/verified/ArithmeticMerge.tex)

[Minimum denominator](../TongWorld/CyclicTolerance.lean) · [Worst case](../TongWorld/UniversalPrecision.lean) · [Exact leading term](../TongWorld/CutAsymptotics.lean) · [Growing cuts](../TongWorld/CutSublinear.lean) · [All cuts](../TongWorld/TensorShared.lean) · [Exact rounding](../TongWorld/DoubleEnergy.lean) · [Optimal threshold](../TongWorld/SharpRounding.lean) · [Examples](../TongWorld/RoundingExamples.lean)

## Verification scope

The [recorded build](verification/current-build.json) lists **4,109 public theorems in 1,180 Lean modules**. The [kernel audit](verification/current-kernel-audit.log) covers 22,814 theorem declarations among 43,352 safe declarations. The project checks found no proof placeholders or custom axioms. These counts describe the formal library. They do not measure the percentage of prose formalized.

The formal library covers finite and continuous probability, clocks and causal geometry, spectral operators with explicit unbounded domains, quantum information, and actual field and metric actions. The [build report](verification/current-build.json) gives the checked declaration counts, exact source hashes and complete axiom output. The [source inventory](theorem-inventory.json) lists each checked public declaration. The general measurement theorem in the observer paper has an analytic proof.

The major continuous chains now include the ergodic clock limit, Gaussian normalizers and moments, heat resolvents, spectral logarithm and strong evolution, actual recursive random-access channels, mixed-state storage bounds, field stationarity, and the Einstein–Hilbert equation with the stated matter-action convention. The [theorem explorer](https://world.stonezhang.com/#theorems) links declarations to their source lines.

The [GitHub workflow](https://github.com/tongmd/tongWorld/actions/workflows/build.yml) repeats the Lean and paper checks on every push. The source inventory checks module and public-theorem coverage. The kernel scan traverses every safe project declaration, including private and generated proofs and unused definitions, and rejects unapproved axioms. The complete run also checks its proof-input hashes.

The library certifies mathematical consequences of explicit hypotheses. Extension of the finite intervention result to physical clocks, continuum emergence, operational interpretation and gravitational dominance remain physical research questions. Named external background results, including full quantum-field reconstruction and curved-manifold heat coefficients, are identified separately from the proofs supplied here. Local action stationarity and its Einstein equation are checked under the stated regularity and boundary assumptions.

[Run the checks locally](REPRODUCING.md) · [Lean library](../TongWorld/) · [Reading the verification results](RESEARCH_NOTES.md#reading-the-verification-results) · [Axiom audit](../Audit.lean)
