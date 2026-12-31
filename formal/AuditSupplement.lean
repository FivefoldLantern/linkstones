import CutCensus
import AllOpenings
import AtlasRoots
import PrintedTables
import Illustrations
import VirtualPath
import Reductions
import Isolated

import Lean.Util.CollectAxioms
import Lean.Elab.Command

/-! Audit the supplemental modules separately from the original package.
The negative controls remove replies, misstate an opening count and
ask for an illegal private move. -/
open LinkStones in
example : Replay.checkRows Replay.families 14 Replay.lines14.tail = false := by decide +kernel
open LinkStones in
example : Column.tests 3 0 Column.examples3 = false := by decide +kernel
open LinkStones in
example : Interface.entry Interface.deck4 1 0 0 1 1 1 0 = Interface.invalid := by decide +kernel

set_option maxHeartbeats 0 in
open Lean Elab Command in
run_cmd do
  let env ← getEnv
  let extra : Array String := #["JoinRecords","SupportGame","Reductions","Isolated","Choices","InterfaceTest","Cut4Data","Cut4Part0","Cut4Part1","Cut4Part2","Cut4Part3","Cut4Part4","Cut4Part5","Cut4Part6","Cut4Results","Cut5Data","Cut5Part0","Cut5Part1","Cut5Part2","Cut5Part3","Cut5Part4","Cut5Part5","Cut5Part6","Cut5Part7","Cut5Part8","Cut5Part9","Cut5Part10","Cut5Part11","Cut5Part12","Cut5Part13","Cut5Part14","Cut5Part15","Cut5Part16","Cut5Part17","Cut5Part18","Cut5Results","TailCuts","RightIndex","Terminal0","Terminal1","Terminal2","Terminal3","Terminal4","Terminal5","Terminal6","Terminal7","CutCensus","StripSearch","StripIndex","StripRun0","StripRun48","StripRun96","StripRun144","StripRun192","StripRun240","StripRun288","StripRun336","StripAtlas","ReplayProof","StripFamilies","CheckFamily8","CheckFamily18","CheckFamily28","CheckFamily33","CheckFamily38","CheckFamily40","CheckFamily42","CheckFamily44","CheckFamily47","CheckFamily49","CheckFamily51","CheckFamily53","CheckFamily54","CheckFamily55","CheckFamily56","ReplayTotals","VirtualPath","PrintedTables","Illustrations","EightSearch","AtlasData","AtlasRanges","AtlasRoots","OpeningRows0.Run0","OpeningRows0.Run1","OpeningRows0.Run2","OpeningRows0.Run3","OpeningRows0.Run4","OpeningRows0.Run5","OpeningRows0.Run6","OpeningRows0.Run7","OpeningRows0.Run8","OpeningRows0.Run9","OpeningRows0.Run10","OpeningRows0.Run11","OpeningRows1.Run12","OpeningRows1.Run13","OpeningRows1.Run14","OpeningRows1.Run15","OpeningRows1.Run16","OpeningRows1.Run17","OpeningRows1.Run18","OpeningRows1.Run19","OpeningRows1.Run20","OpeningRows1.Run21","OpeningRows1.Run22","OpeningRows1.Run23","OpeningRows2.Run24","OpeningRows2.Run25","OpeningRows2.Run26","OpeningRows2.Run27","OpeningRows2.Run28","OpeningRows2.Run29","OpeningRows2.Run30","OpeningRows2.Run31","OpeningRows2.Run32","OpeningRows2.Run33","OpeningRows2.Run34","OpeningRows2.Run35","OpeningRows3.Run36","OpeningRows3.Run37","OpeningRows3.Run38","OpeningRows3.Run39","OpeningRows3.Run40","OpeningRows3.Run41","OpeningRows3.Run42","OpeningRows3.Run43","OpeningRows3.Run44","OpeningRows3.Run45","OpeningRows3.Run46","OpeningRows3.Run47","OpeningRows4.Run48","OpeningRows4.Run49","OpeningRows4.Run50","OpeningRows4.Run51","OpeningRows4.Run52","OpeningRows4.Run53","OpeningRows4.Run54","OpeningRows4.Run55","OpeningRows4.Run56","OpeningRows4.Run57","OpeningRows4.Run58","OpeningRows4.Run59","OpeningRows5.Run60","OpeningRows5.Run61","OpeningRows5.Run62","OpeningRows5.Run63","OpeningRows5.Run64","OpeningRows5.Run65","OpeningRows5.Run66","OpeningRows5.Run67","OpeningRows5.Run68","OpeningRows5.Run69","OpeningRows5.Run70","OpeningRows5.Run71","OpeningRows6.Run72","OpeningRows6.Run73","OpeningRows6.Run74","OpeningRows6.Run75","OpeningRows6.Run76","OpeningRows6.Run77","OpeningRows6.Run78","OpeningRows6.Run79","OpeningRows6.Run80","OpeningRows6.Run81","OpeningRows6.Run82","OpeningRows6.Run83","OpeningRows7.Run84","OpeningRows7.Run85","OpeningRows7.Run86","OpeningRows7.Run87","OpeningRows7.Run88","OpeningRows7.Run89","OpeningRows7.Run90","OpeningRows7.Run91","OpeningRows7.Run92","OpeningRows7.Run93","OpeningRows7.Run94","OpeningRows7.Run95","OpeningRows8.Run96","OpeningRows8.Run97","OpeningRows8.Run98","OpeningRows8.Run99","OpeningRows8.Run100","OpeningRows8.Run101","OpeningRows8.Run102","OpeningRows8.Run103","OpeningRows8.Run104","OpeningRows8.Run105","OpeningRows8.Run106","OpeningRows8.Run107","OpeningRows9.Run108","OpeningRows9.Run109","OpeningRows9.Run110","OpeningRows9.Run111","OpeningRows9.Run112","OpeningRows9.Run113","OpeningRows9.Run114","OpeningRows9.Run115","OpeningRows9.Run116","OpeningRows9.Run117","OpeningRows9.Run118","OpeningRows9.Run119","OpeningRows10.Run120","OpeningRows10.Run121","OpeningRows10.Run122","OpeningRows10.Run123","OpeningRows10.Run124","OpeningRows10.Run125","OpeningRows10.Run126","OpeningRows10.Run127","OpeningRows10.Run128","OpeningRows10.Run129","OpeningRows10.Run130","OpeningRows10.Run131","OpeningRows11.Run132","OpeningRows11.Run133","OpeningRows11.Run134","OpeningRows11.Run135","OpeningRows11.Run136","OpeningRows11.Run137","OpeningRows11.Run138","OpeningRows11.Run139","OpeningRows11.Run140","OpeningRows11.Run141","OpeningRows11.Run142","OpeningRows11.Run143","OpeningRows12.Run144","OpeningRows12.Run145","OpeningRows12.Run146","OpeningRows12.Run147","OpeningRows12.Run148","OpeningRows12.Run149","OpeningRows12.Run150","OpeningRows12.Run151","OpeningRows12.Run152","OpeningRows12.Run153","OpeningRows12.Run154","OpeningRows12.Run155","OpeningRows13.Run156","OpeningRows13.Run157","OpeningRows13.Run158","OpeningRows13.Run159","OpeningRows13.Run160","OpeningRows13.Run161","OpeningRows13.Run162","OpeningRows13.Run163","OpeningRows13.Run164","OpeningRows13.Run165","OpeningRows13.Run166","OpeningRows13.Run167","OpeningRows14.Run168","OpeningRows14.Run169","OpeningRows14.Run170","OpeningRows14.Run171","OpeningRows14.Run172","OpeningRows14.Run173","OpeningRows14.Run174","OpeningRows14.Run175","OpeningRows14.Run176","OpeningRows14.Run177","OpeningRows14.Run178","OpeningRows14.Run179","AllOpenings"]
  let allowed := #[`propext, `Classical.choice, `Quot.sound]
  let mut modules : Nat := 0
  let mut decls : Nat := 0
  let mut thms : Nat := 0
  let mut seen : NameSet := {}
  for i in [:env.header.moduleNames.size] do
    let mod := env.header.moduleNames[i]!
    unless extra.contains mod.toString do continue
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
  if modules != 264 || thms == 0 then throwError "unexpected module count or empty audit"
  logInfo m!"PASS {modules} modules, {decls} declarations, {thms} theorems. Axioms {seen.toList}"
