import TongWorld
import Lean.Util.CollectAxioms

/-! This audit enumerates the imported kernel environment, independently of
the source inventory. It includes private/generated declarations and unused proof-valued definitions,
and rejects
every axiom other than Lean/mathlib's three standard logical foundations. -/
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut total := 0
  let mut safeTotal := 0
  -- Reuse the standard collector's visited set across declarations. Its union
  -- of transitive dependencies has exactly the same allowlist condition as
  -- checking each declaration separately, without traversing mathlib again.
  let mut collected : CollectAxioms.State := {}
  for (name, info) in env.constants.toList do
    let some idx := env.getModuleIdxFor? name | continue
    let moduleName := env.header.moduleNames[idx.toNat]!
    if !(moduleName == `TongWorld || moduleName.toString.startsWith "TongWorld.") then continue
    -- Compiler-generated unsafe IR axioms cannot occur in safe proofs.
    -- Safe axioms are rejected even if no declaration refers to them.
    if info.isAxiom && !info.isUnsafe then
      throwError "Unapproved project axiom {name} ({moduleName})"
    if info.isUnsafe then continue
    safeTotal := safeTotal + 1
    if info.isTheorem then total := total + 1
    let (_, next) := ((CollectAxioms.collect name).run env).run collected
    collected := next
    for axiomName in collected.axioms do
      unless allowed.contains axiomName do
        throwError "Unapproved axiom {axiomName} in {name} ({moduleName})"
  logInfo m!"Kernel audit: {total} theorem declarations; {safeTotal} safe declarations; only approved foundational axioms."
