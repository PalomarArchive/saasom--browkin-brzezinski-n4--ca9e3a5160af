module

public import Lean
import all BrowkinN4Solution

/-! # Kernel and dependency checks

Invoke `fullAudit` in an ordinary (non-module) Lean environment to see all
private proof bodies. It checks each endpoint independently, so that either
lower result acquiring a dependency on the upper proof fails the audit.
-/

open Lean
namespace BrowkinN4Audit

private meta def allowed := #[`propext, `Classical.choice, `Quot.sound]

private meta def targets := #[``BrowkinBrzezinskiN4.browkin_brzezinski_four_upper,
  ``BrowkinBrzezinskiN4.browkin_brzezinski_four_lower,
  ``BrowkinBrzezinskiN4.browkin_brzezinski_four_slope_three_unbounded,
  ``BrowkinBrzezinskiN4.browkin_brzezinski_four_exact_limsup]

private meta def recheck (env : Environment) (t : TheoremVal) : MetaM Unit := do
  let .ok ty := Lean.Kernel.check env {} t.value | throwError "kernel rejected {t.name}"
  unless Lean.Kernel.isDefEqGuarded env {} ty t.type do throwError "wrong type for {t.name}"

run_meta do
  let env ← getEnv
  if (env.getModuleIdx? `BrowkinN4Challenge).isSome then throwError "imported challenge"
  for n in targets do
    let some (.thmInfo t) := env.checked.get.find? n | throwError "expected theorem {n}"
    recheck env t
    let axioms ← Lean.collectAxioms n
    unless axioms == allowed do throwError "unexpected axioms in {n} {axioms}"
    logInfo m!"{n} kernel checked, axioms={axioms}"

private meta def closure (env : Environment) (root : Name) (independent : Bool) : MetaM Unit := do
  let mut todo := #[root]
  let mut seen : NameHashSet := {}
  let mut imports : NameSet := {}
  let mut primitive : NameSet := {}
  while !todo.isEmpty do
    let n := todo.back!
    todo := todo.pop
    if seen.contains n then continue
    seen := seen.insert n
    let some c := env.checked.get.find? n | throwError "missing declaration {n}"
    if let some i := env.getModuleIdxFor? n then
      imports := imports.insert env.header.moduleNames[i.toNat]!
    if let .axiomInfo _ := c then primitive := primitive.insert n
    todo := todo ++ c.type.getUsedConstants
    if let some v := c.value? (allowOpaque := true) then todo := todo ++ v.getUsedConstants
    if let .inductInfo i := c then todo := todo ++ i.ctors.toArray
    if let .recInfo r := c then
      todo := todo ++ r.all.toArray
      for rule in r.rules do todo := todo ++ rule.rhs.getUsedConstants
  let ax := primitive.toArray.qsort Name.lt
  unless ax == allowed do throwError "{root} unexpected axioms {ax}"
  let oai := imports.toArray.filter fun m => (`OAI).isPrefixOf m
  if independent && !oai.isEmpty then throwError "{root} uses {oai}"
  logInfo m!"{root} reaches {seen.size} declarations in {imports.toArray.size} modules, {oai.size} OAI modules, axioms={ax}"

/-- Recheck the solution and vendored proofs, then follow dependencies recursively. -/
public meta def fullAudit : MetaM Unit := do
  let env ← getEnv
  if (env.getModuleIdx? `BrowkinN4Challenge).isSome then throwError "imported challenge"
  let mut proofs : Nat := 0
  let mut decls : Nat := 0
  let mut mods : Nat := 0
  for m in env.header.moduleNames do
    unless m == `BrowkinN4Solution || (`BrowkinN4).isPrefixOf m || (`OAI).isPrefixOf m do continue
    mods := mods + 1
    let some idx := env.getModuleIdx? m | throwError "missing module {m}"
    for c in env.header.moduleData[idx.toNat]!.constants do
      decls := decls + 1
      for ax in ← Lean.collectAxioms c.name do
        unless allowed.contains ax do throwError "{c.name} uses {ax}"
      if let .thmInfo t := c then
        recheck env t
        proofs := proofs + 1
  logInfo m!"Swept {mods} modules, {decls} declarations, {proofs} kernel-checked theorem bodies"
  for n in targets do
    let independent := n == `BrowkinBrzezinskiN4.browkin_brzezinski_four_lower ||
      n == `BrowkinBrzezinskiN4.browkin_brzezinski_four_slope_three_unbounded
    closure env n independent

end BrowkinN4Audit
