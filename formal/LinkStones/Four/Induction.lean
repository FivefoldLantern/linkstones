import LinkStones.Four.Plays
import LinkStones.Four.PlaysFlip

/-! Generated witnesses. All steps are checked by the Lean kernel. -/
set_option maxHeartbeats 12000000
namespace LinkStones.Four
theorem transitions : ∀ i, ∃ ls, verified fam (fam i) ls = true := by
  intro i
  cases i
  · exact ⟨_, checked_r1⟩
  · exact ⟨_, checked_r2⟩
  · exact ⟨_, checked_r3⟩
  · exact ⟨_, checked_r4⟩
  · exact ⟨_, checked_r5⟩
  · exact ⟨_, checked_r6⟩
  · exact ⟨_, checked_r7⟩
  · exact ⟨_, checked_r8⟩
  · exact ⟨_, checked_r9⟩
  · exact ⟨_, checked_r10⟩
  · exact ⟨_, checked_r11⟩
  · exact ⟨_, checked_r12⟩
  · exact ⟨_, checked_r13⟩
  · exact ⟨_, checked_r14⟩
  · exact ⟨_, checked_r15⟩
  · exact ⟨_, checked_r16⟩
  · exact ⟨_, checked_r17⟩
  · exact ⟨_, checked_r18⟩
  · exact ⟨_, checked_r19⟩
  · exact ⟨_, checked_r20⟩
  · exact ⟨_, checked_r21⟩
  · exact ⟨_, checked_r22⟩
  · exact ⟨_, checked_r23⟩
  · exact ⟨_, checked_r24⟩
  · exact ⟨_, checked_r25⟩
  · exact ⟨_, checked_r26⟩
  · exact ⟨_, checked_r27⟩
  · exact ⟨_, checked_r28⟩
  · exact ⟨_, checked_r29⟩
  · exact ⟨_, checked_r30⟩
  · exact ⟨_, checked_r31⟩
  · exact ⟨_, checked_r32⟩
  · exact ⟨_, checked_r33⟩
  · exact ⟨_, checked_r34⟩
  · exact ⟨_, checked_r35⟩
  · exact ⟨_, checked_r36⟩
  · exact ⟨_, checked_r37⟩
  · exact ⟨_, checked_r38⟩
  · exact ⟨_, checked_r39⟩
  · exact ⟨_, checked_r40⟩
  · exact ⟨_, checked_r41⟩
  · exact ⟨_, checked_r42⟩
  · exact ⟨_, checked_r43⟩
  · exact ⟨_, checked_r44⟩
  · exact ⟨_, checked_r45⟩
  · exact ⟨_, checked_r46⟩
  · exact ⟨_, checked_r47⟩
  · exact ⟨_, checked_r48⟩
  · exact ⟨_, checked_r49⟩
  · exact ⟨_, checked_r50⟩
  · exact ⟨_, checked_r51⟩
  · exact ⟨_, checked_r52⟩
  · exact ⟨_, checked_r53⟩
  · exact ⟨_, checked_r54⟩
  · exact ⟨_, checked_r55⟩
  · exact ⟨_, checked_r56⟩
  · exact ⟨_, checked_r1f⟩
  · exact ⟨_, checked_r2f⟩
  · exact ⟨_, checked_r3f⟩
  · exact ⟨_, checked_r4f⟩
  · exact ⟨_, checked_r5f⟩
  · exact ⟨_, checked_r6f⟩
  · exact ⟨_, checked_r7f⟩
  · exact ⟨_, checked_r8f⟩
  · exact ⟨_, checked_r9f⟩
  · exact ⟨_, checked_r10f⟩
  · exact ⟨_, checked_r11f⟩
  · exact ⟨_, checked_r12f⟩
  · exact ⟨_, checked_r13f⟩
  · exact ⟨_, checked_r14f⟩
  · exact ⟨_, checked_r15f⟩
  · exact ⟨_, checked_r16f⟩
  · exact ⟨_, checked_r17f⟩
  · exact ⟨_, checked_r18f⟩
  · exact ⟨_, checked_r19f⟩
  · exact ⟨_, checked_r20f⟩
  · exact ⟨_, checked_r21f⟩
  · exact ⟨_, checked_r22f⟩
  · exact ⟨_, checked_r23f⟩
  · exact ⟨_, checked_r24f⟩
  · exact ⟨_, checked_r25f⟩
  · exact ⟨_, checked_r26f⟩
  · exact ⟨_, checked_r27f⟩
  · exact ⟨_, checked_r28f⟩
  · exact ⟨_, checked_r29f⟩
  · exact ⟨_, checked_r30f⟩
  · exact ⟨_, checked_r31f⟩
  · exact ⟨_, checked_r32f⟩
  · exact ⟨_, checked_r33f⟩
  · exact ⟨_, checked_r34f⟩
  · exact ⟨_, checked_r35f⟩
  · exact ⟨_, checked_r36f⟩
  · exact ⟨_, checked_r37f⟩
  · exact ⟨_, checked_r38f⟩
  · exact ⟨_, checked_r39f⟩
  · exact ⟨_, checked_r40f⟩
  · exact ⟨_, checked_r41f⟩
  · exact ⟨_, checked_r42f⟩
  · exact ⟨_, checked_r43f⟩
  · exact ⟨_, checked_r44f⟩
  · exact ⟨_, checked_r45f⟩
  · exact ⟨_, checked_r46f⟩
  · exact ⟨_, checked_r47f⟩
  · exact ⟨_, checked_r48f⟩
  · exact ⟨_, checked_r49f⟩
  · exact ⟨_, checked_r50f⟩
  · exact ⟨_, checked_r51f⟩
  · exact ⟨_, checked_r52f⟩
  · exact ⟨_, checked_r53f⟩
  · exact ⟨_, checked_r54f⟩
  · exact ⟨_, checked_r55f⟩
  · exact ⟨_, checked_r56f⟩

theorem certified (i : Idx) (h : Nat) (hg : (fam i).good h) :
    ((fam i).board h).loss :=
  all_families fam early transitions i h hg

end LinkStones.Four
