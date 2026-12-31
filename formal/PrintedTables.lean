import LinkStones
import ReplayTotals

/-! The paper uses four consecutive bits, the inductive proof five
including a separator. Compare every family with the inductive proof. -/
namespace LinkStones.Replay
set_option maxRecDepth 30000
set_option maxHeartbeats 0
set_option Elab.async false

def ids : List Four.Idx := [.r1,.r2,.r3,.r4,.r5,.r6,.r7,.r8,.r9,.r10,.r11,.r12,.r13,.r14,.r15,.r16,.r17,.r18,.r19,.r20,.r21,.r22,.r23,.r24,.r25,.r26,.r27,.r28,.r29,.r30,.r31,.r32,.r33,.r34,.r35,.r36,.r37,.r38,.r39,.r40,.r41,.r42,.r43,.r44,.r45,.r46,.r47,.r48,.r49,.r50,.r51,.r52,.r53,.r54,.r55,.r56]
def lift : Nat → Nat → Nat
  | 0,_ => 0
  | n+1,x => x%16 ||| (lift n (x >>> 4) <<< 5)

theorem aligned_families :
    ids.length = families.length ∧
    ((ids.zip families).all fun (i,f) =>
       let a := Four.fam i
       a.height == 4 && a.width == (f.len/4)*5 && a.residue == f.residue &&
       a.root.w == lift 12 f.w && a.root.b == lift 12 f.b) = true := by decide +kernel

theorem shortest (i : Four.Idx) (h : i ∈ ids) :
    ((Four.fam i).board (Four.fam i).residue).loss := by
  apply Four.certified
  have e : (ids.all fun j => decide ((Four.fam j).residue > 0)) = true := by decide +kernel
  exact ⟨of_decide_eq_true (List.all_eq_true.mp e i h),rfl⟩

theorem nine : ((Four.fam .r22f).board 6).loss :=
  Four.certified .r22f 6 (by unfold Four.Family.good; decide +kernel)

theorem row14 (t : Nat) (m : Nat) (h : m = 4 ∨ m = 256 ∨ m = 260) :
    let p := (Four.fam .r14).board (3+t)
    let b := Four.diff 388 m
    Four.Legal p.b m ∧ Four.Legal (p.act m 0).b b ∧
    (p.act m 0).act b 0 = (Four.fam .r22).board (2+t) := by
  rcases h with rfl|rfl|rfl <;> dsimp only <;>
    rw [Four.Family.append,Four.Family.append,
        Four.Pos.pad_act _ (by decide),Four.Pos.pad_act _ (by decide)] <;>
    exact ⟨by change Four.Legal ((Four.fam .r14).board 3).b _
              unfold Four.Legal Four.Sub
              decide,
      by change Four.Legal ((((Four.fam .r14).board 3).act _ 0).b) _
         unfold Four.Legal Four.Sub
         decide,rfl⟩

#print axioms aligned_families
#print axioms shortest
#print axioms nine
#print axioms row14
#print axioms LinkStones.Four.transitions
#print axioms LinkStones.Four.certified
#print axioms LinkStones.Four.Family.append
#print axioms LinkStones.Four.long_step
#print axioms LinkStones.Four.Pos.pad_act
#print axioms LinkStones.Four.follows_ok
#print axioms LinkStones.last_stone
#print axioms LinkStones.losing_iff
#print axioms LinkStones.Four.Atlas.exact_list
#print axioms LinkStones.Four.Atlas.lengths
#print axioms LinkStones.narrow
end LinkStones.Replay
