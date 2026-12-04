#!/usr/bin/env python3
"""Build the static theorem index and audited summary from the repository."""
import json
from pathlib import Path
import re

ROOT = Path(__file__).resolve().parents[1]
FAMILIES = {
    "Law & Unification": r"Law|FourierFlow|FoundationalIdentifiability|ContinuousSelection|ContinuousEntropy|ConfigurationSpaceCrystallization|Bessel",
    "Critical & Quenched": r"Critical|Quenched|Asymptotics|SelectionLogBounds",
    "Order & Tournaments": r"Tournament|DisjointTriangle|TemporalSelection|TemporalPosterior|OrderSelection|GraphSelection|InterventionRepair|SharedBudget|DAG|SCC|Crystallization|BooleanCircuits|HierarchicalPattern|ModularHierarchy|SelfParent",
    "Multiscale & Geometry": r"Geometry|Geodesic|Metric|Curvature|Ricci|Einstein|Palatini|LeviCivita|Diamond|Hierarchy|Coordinate|Coarse|Lorentz|Causal|Eikonal|VariationalRG|RankApproximation|Heat|FieldCalculus|FieldStationarity|BoxVariation|BoxParameter|Fisher|TensorContractions|SymmetricTensor|DimensionalSelection",
    "Quantum & Topology": r"Quantum|RelationalCycle|Hilbert|Spectral|Semigroup|CHSH|POVM|KleinGordon|Schrodinger|Dispersion|Spinor|Maxwell|ClassicalFields|TwoField|Tensor|PureState|Gaussian|FreeMode|Hermitian|RandomAccess",
}
FALLBACK = "Observers & Dynamics"


def write_json(directory, name, data):
    (directory / name).write_text(
        json.dumps(data, ensure_ascii=False, separators=(",", ":")) + "\n", encoding="utf-8"
    )


def main():
    inventory = json.loads((ROOT / "docs/theorem-inventory.json").read_text())
    rows = []
    for item in inventory:
        source = Path(item["source"])
        if source.parent != Path("TongWorld") or not (ROOT / source).is_file():
            raise ValueError(f"Unexpected theorem source {source}")
        module = source.stem
        category = next((label for label, pattern in FAMILIES.items()
                         if re.search(pattern, module)), FALLBACK)
        rows.append(dict(name=item["name"], module=module, line=item["line"], category=category))
    report = (ROOT / "docs/BUILD_STATUS.md").read_text()
    fields = {
        "modules": "Lean 4 modules", "publicTheorems": "public theorems",
        "kernelTheorems": "kernel theorem declarations", "safeDeclarations": "safe declarations",
    }
    summary = {key: int(re.search(r"\*\*([\d,]+) " + label, report.replace("\n", " "))
                        .group(1).replace(",", "")) for key, label in fields.items()}
    summary.update(lean=(ROOT / "lean-toolchain").read_text().strip().split(":")[-1],
                   sorry=0, customAxioms=0)
    if "zero `sorry` and zero\ncustom axioms" not in report:
        raise ValueError("Check the audit status before publishing")
    if (len(rows) != summary["publicTheorems"]
            or len({row["name"] for row in rows}) != len(rows)
            or len({row["module"] for row in rows}) != summary["modules"]):
        raise ValueError("The theorem inventory disagrees with the build report")
    directory = ROOT / "site/data"
    directory.mkdir(parents=True, exist_ok=True)
    write_json(directory, "theorems.json", rows)
    write_json(directory, "summary.json", summary)
    print(f'{len(rows):,} public theorems across {summary["modules"]} modules')


if __name__ == "__main__":
    main()
