#!/usr/bin/env python3
"""Build the audited theorem data and deployable static site."""
import hashlib
import json
from pathlib import Path
import re
import runpy
from shutil import copy2, copytree, rmtree
from tempfile import TemporaryDirectory

ROOT = Path(__file__).resolve().parents[1]
ARITHMETIC_NAMESPACES = ("TongWorld.ArithmeticCuts.", "TongWorld.RecordMerge.", "TongWorld.RecordExamples.")
FAMILIES = {
    "Law & Unification": r"Law|FourierFlow|FoundationalIdentifiability|ContinuousSelection|ContinuousEntropy|ConfigurationSpaceCrystallization|(?<!Haar)Bessel(?!Laplace)",
    "Critical & Quenched": r"Critical|Quenched|(?<!Cut)(?<!Tensor)Asymptotics|SelectionLogBounds|^Sparse|^Haar|^Ordered|^Cutoff|^CenteredCutoff|^SharpCutoff|HarmonicPartition|BesselLaplace",
    "Order & Tournaments": r"TrimerIdentity|MarkedEnumeration|DistinctGrid|MarkedTransfer|MarkedProcess|IntervalGrid|MarkedIntervals|PoissonIntervals|PoissonCoefficients|IntervalProbabilities|StrongComponentTail|SmallComponents|ParentFactorization|SourceDecomposition|RenewalTransfer|ModularEnumeration|MovingWindow|BurnsideDrift|FallibleRecords|Tournament|DisjointTriangle|TemporalSelection|TemporalPosterior|OrderSelection|GraphSelection|InterventionRepair|SharedBudget|DAG|SCC|Crystallization|BooleanCircuits|HierarchicalPattern|ModularHierarchy|SelfParent",
    "Multiscale & Geometry": r"^Tensor(Budget|CRT|Upper|Asymptotics|Shared|SignedUpper|Splice|Diagonal|Rounding|Parity)$|^Saturated|^Matrix(ZeroUpper|Rounding)$|^Round(Budget|Parity)$|ContinuumBall|LatticeBoxes|LatticeNormal|KernelResidues|KernelIncidence|ShortRelations|SelectedKernels|IntegralOuter|ResidueCapacity|UniversalPacking|UniversalPrecision|CyclicGrid|CyclicRadix|CyclicTolerance|ToleranceLower|ResidualMinor|ResidualVolume|ShortRadix|BlockRadix|CutBudget|CutPrecision|CutSublinear|CutReplication|CutIntegral|CutFactors|CutSlots|CutCRT|CutLift|CutSharpLower|CutSharpUpper|CutScale|CutAsymptotics|Arithmetic|InverseCuts|JointCuts|SharedIndexCuts|RobustMerge|PrecisionLower|CyclicDecoder|CyclicEnergy|CyclicPrecision|RecordQuotient|LocalLatticeClock|Geometry|Geodesic|Metric|Curvature|Ricci|Einstein|Palatini|LeviCivita|Diamond|Hierarchy|Coordinate|Coarse|Lorentz|Causal|Eikonal|VariationalRG|RankApproximation|Heat|FieldCalculus|FieldStationarity|BoxVariation|BoxParameter|Fisher|TensorContractions|SymmetricTensor|DimensionalSelection",
    "Quantum & Topology": r"Quantum|RelationalCycle|Hilbert|Spectral|Semigroup|CHSH|POVM|KleinGordon|Schrodinger|Dispersion|Spinor|Maxwell|ClassicalFields|TwoField|Tensor|PureState|Gaussian|FreeMode|Hermitian|RandomAccess",
}
FALLBACK = "Observers & Dynamics"
PAPERS = ("SharedLaws", "ObserverConstraints", "OrderSelection", "ConfigurationStatisticalMechanics", "TongWorld")
PROOF_NOTES = ("RecordDenominators", "RankBudgets")
ANIMATIONS = ("crystallization_phase_transition", "heterogeneous_law_unification",
              "witten_and_topological_phase")


def write_json(directory, name, data):
    (directory / name).write_text(
        json.dumps(data, ensure_ascii=False, separators=(",", ":")) + "\n", encoding="utf-8"
    )


def build_bundle():
    target = ROOT / "build/site-dist"
    target.parent.mkdir(parents=True, exist_ok=True)
    with TemporaryDirectory(prefix="site-stage-", dir=target.parent) as staging:
        bundle = Path(staging) / "site-dist"
        copytree(ROOT / "site", bundle)
        for folder, source, names, extension in (
            ("animations", "assets/animations", ANIMATIONS, ".gif"),
            ("papers", "paper", PAPERS, ".pdf"),
            ("papers", "paper/verified", PROOF_NOTES, ".pdf"),
        ):
            destination = bundle / folder
            destination.mkdir(exist_ok=True)
            for name in names:
                copy2(ROOT / source / (name + extension), destination)
        # Keep citations to the original monograph URL working.
        copy2(bundle / "papers/TongWorld.pdf", bundle / "papers/SelectionReconstruction.pdf")
        if target.exists():
            rmtree(target)
        bundle.rename(target)
    print(f"Static site staged at {target.relative_to(ROOT)}")


def main():
    inventory = json.loads((ROOT / "docs/theorem-inventory.json").read_text())
    rows = []
    for item in inventory:
        source = Path(item["source"])
        if (source.parts[:1] != ("TongWorld",) or ".." in source.parts
                or source.suffix != ".lean" or not (ROOT / source).is_file()):
            raise ValueError(f"Unexpected theorem source {source}")
        module = source.relative_to("TongWorld").with_suffix("").as_posix()
        if item["name"].startswith(ARITHMETIC_NAMESPACES):
            category = "Arithmetic Tensor Geometry"
        else:
            category = next((label for label, pattern in FAMILIES.items()
                             if re.search(pattern, module)), FALLBACK)
        rows.append(dict(name=item["name"], module=module, line=item["line"], category=category))
    verification = ROOT / "docs/verification"
    record = verification / "current-build.json"
    if not record.is_file():
        raise ValueError("Current Lean audit record is missing")
    lean = json.loads(record.read_text()).get("lean", {})
    if lean.get("status", "").lower() not in {"pass", "passed"}:
        raise ValueError("The current Lean kernel audit has not passed")
    manifest = verification / "current-proof-source-hashes.json"
    digest = hashlib.sha256(manifest.read_bytes()).hexdigest()
    if digest != lean["source_manifest_sha256"]:
        raise ValueError("Proof manifest differs from the audited record")
    proof_sources = runpy.run_path(str(ROOT / "scripts/proof-hashes.py"))["snapshot"]()
    if json.loads(manifest.read_text()) != proof_sources:
        raise ValueError("Lean inputs differ from the audited sources")
    summary = dict(modules=lean["modules"], publicTheorems=lean["public_theorems"],
                   kernelTheorems=lean["kernel_theorems"], safeDeclarations=lean["safe_declarations"],
                   lean=(ROOT / "lean-toolchain").read_text().strip().split(":")[-1],
                   sorry=0, customAxioms=0)
    modules = sum(name.startswith("TongWorld/") and name.endswith(".lean")
                  for name in proof_sources)
    if (len(rows) != summary["publicTheorems"] or modules != summary["modules"]
            or len({row["name"] for row in rows}) != len(rows)):
        raise ValueError("The theorem inventory disagrees with the kernel audit")
    directory = ROOT / "site/data"
    directory.mkdir(parents=True, exist_ok=True)
    write_json(directory, "theorems.json", rows)
    write_json(directory, "summary.json", summary)
    print(f'{len(rows):,} public theorems across {summary["modules"]} modules')
    build_bundle()


if __name__ == "__main__":
    main()
