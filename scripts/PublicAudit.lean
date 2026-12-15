import TongWorld
import Lean.Util.CollectAxioms

/-!
Batch equivalent of the per-theorem dependency query in Audit.lean for
Lean 4.19.0. This follows exactly the constant edges of CollectAxioms,
including the constructor edges of inductives and the bodies of opaques.
Traverse the reverse graph once per foundation. Cycles need no special
handling. The standard whole-environment KernelAudit is run independently.
-/

open Lean Elab Command
namespace PublicAudit

private def edges (c : ConstantInfo) : Array Name :=
  match c with
  | .axiomInfo _ | .quotInfo _ => #[]
  | .defnInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .thmInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .opaqueInfo v => v.type.getUsedConstants ++ v.value.getUsedConstants
  | .ctorInfo v => v.type.getUsedConstants
  | .recInfo v => v.type.getUsedConstants
  | .inductInfo v => v.type.getUsedConstants ++ v.ctors.toArray

private partial def reaches (graph : Std.HashMap Name (List Name)) (root : Name) : Std.HashSet Name := Id.run do
  let mut seen : Std.HashSet Name := {}
  seen := seen.insert root
  let mut todo := [root]
  while !todo.isEmpty do
    let n :: ns := todo | break
    todo := ns
    for parent in graph.getD n [] do
      if !seen.contains parent then
        seen := seen.insert parent
        todo := parent :: todo
  return seen

run_cmd do
  let env ← getEnv
  let inputs ← IO.FS.readFile "Audit.lean"
  let mut targets := #[]
  let mut collected : CollectAxioms.State := {}
  for line in inputs.splitOn "\n" do
    if !line.startsWith "#print axioms " then continue
    let n := (line.drop "#print axioms ".length).trim.toName
    let some info := env.checked.get.find? n | throwError "Unknown theorem {n}"
    unless info.isTheorem do throwError "Expected theorem {n}"
    targets := targets.push n
    let (_, next) := ((CollectAxioms.collect n).run env).run collected
    collected := next
  if targets.isEmpty then throwError "No public theorems"
  let mut reverse : Std.HashMap Name (List Name) := {}
  for n in collected.visited do
    let some c := env.checked.get.find? n | throwError "Unresolved dependency {n}"
    for dep in edges c do
      unless collected.visited.contains dep do throwError "Unvisited edge to {dep}"
      reverse := reverse.insert dep (n :: reverse.getD dep [])
  let mut closures := #[]
  for a in collected.axioms do
    unless #[`propext, `Classical.choice, `Quot.sound].contains a do
      throwError "Unapproved axiom {a}"
    closures := closures.push (a, reaches reverse a)
  for n in targets do
    let ax := closures.toList.filterMap fun (a, ns) => if ns.contains n then some a else none
    if ax.isEmpty then IO.println s!"'{n}' does not depend on any axioms"
    else IO.println s!"'{n}' depends on axioms: {ax}"

end PublicAudit
