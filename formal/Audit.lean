import LinkStones
import Lean.Util.CollectAxioms
import Lean.Elab.Command

open LinkStones
#check Geometry.Move
#print Geometry.Move
#print Geometry.Opening
#check last_stone
#check losing_iff
#check four_rows
#check four_opening
#check Four.second
#check Four.column_bound
#check Four.period_five
#check Four.least_period
#check Four.Atlas.exact_list
#check Four.Atlas.nodup
#check Four.Atlas.lengths
#check narrow
#check squares
#check Geometry.Tree.root_opening
#check Geometry.family_A
#check Geometry.family_B
#check Geometry.family_C
#check Geometry.family_D
#check Geometry.family_E
#check Seven.bottomTail
#check five_rows
#check five_opening
#check sixteen
#check Eight.cornerReplies8

#print axioms four_rows
#print axioms four_opening
#print axioms Four.column_bound
#print axioms Four.period_five
#print axioms Four.least_period
#print axioms Four.Atlas.exact_list
#print axioms last_stone
#print axioms losing_iff
#print axioms narrow
#print axioms squares
#print axioms Geometry.Tree.root_opening
#print axioms Seven.bottomTail
#print axioms five_rows
#print axioms five_opening
#print axioms sixteen
#print axioms Eight.cornerReplies8

/- As negative controls, drop a required response and try to pass instead
of replying. Both altered certificates must fail. -/
open LinkStones.Four in
example : verified fam (fam .r1) play_r1.tail = false := by decide +kernel

open LinkStones.Four in
example : verified fam (fam .r1)
    (⟨1, 0, .r8f, 2, []⟩ :: play_r1.tail) = false := by decide +kernel

/- Reject all local axioms, including unused ones. Check the transitive
dependencies of every declaration, including generated witnesses. -/
set_option maxHeartbeats 20000000 in
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut seen : NameSet := {}
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless (`LinkStones).isPrefixOf mod do continue
    modules := modules + 1
    let data := env.header.moduleData[i]!
    for c in data.constants do
      decls := decls + 1
      if let .thmInfo _ := c then thms := thms + 1
      if let .axiomInfo _ := c then throwError "local axiom {c.name}"
      for ax in ← collectAxioms c.name do
        unless allowed.contains ax do
          throwError "unexpected dependency {ax} in {c.name}"
        seen := seen.insert ax
    logInfo m!"checked {mod} ({data.constants.size} declarations)"
  if modules != 45 || thms == 0 then throwError "unexpected module count or empty audit"
  logInfo m!"PASS {modules} modules, {decls} declarations, {thms} theorems. Axioms {seen.toList}"
