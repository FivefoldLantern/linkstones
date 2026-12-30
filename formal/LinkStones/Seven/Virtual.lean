import LinkStones.Seven.Masks

/-! A local sufficient condition for N. The masks need not describe an
entire position. A white bit is empty and unexposed, a black bit is
playable. A closed bit is occupied or exposed. -/
namespace LinkStones.Seven
open Geometry
set_option maxHeartbeats 2000000

structure Frame where
  w : Nat
  b : Nat
  q : Nat

def Closed (a : State) (p : Cell) := a p ∨ Near a p

structure Fits (k c n : Nat) (a : State) (r : Frame) : Prop where
  white : ∀ i, Has (domain k) i → Has r.w i → ¬Closed a (atCell c i)
  black : ∀ i, Has (domain k) i → Has r.b i → Playable 5 n a (atCell c i)
  closed : ∀ i, Has (domain k) i → Has r.q i → Closed a (atCell c i)

def Covers (r t : Frame) := sub t.w r.w && sub t.b r.b && sub t.q r.q

def fresh (k : Nat) (r : Frame) (d : Nat) :=
  diff (edge d &&& domain k) (r.q ||| r.b)
def scope (k : Nat) (r : Frame) (d : Nat) :=
  diff ((r.b ||| edge r.w ||| fresh k r d) &&& domain k)
    (d ||| diff r.w (edge d))

def next (r : Frame) (d s : Nat) : Frame :=
  let a := edge (d ||| s)
  ⟨diff r.w a, diff (r.b ||| ((r.w ||| edge r.w) &&& a)) (d ||| s),
    r.q ||| r.b ||| d ||| s ||| a⟩

def legal (k : Nat) (r : Frame) (d : Nat) :=
  d != 0 && sub d (r.b &&& domain k &&& safe k) && sub r.w (domain k &&& safe k)

def Forces (k : Nat) (r : Frame) :=
  ∀ {c n : Nat} {a : State}, Window k c n → Fits k c n a r → Winning 5 n a

variable {k c n i j d s : Nat} {a x z : State} {r t : Frame}

theorem Fits.weaken (h : Fits k c n a r) (f : Covers r t) : Fits k c n a t := by
  simp only [Covers,Bool.and_eq_true,subset] at f
  exact ⟨fun i hi hm => h.white i hi (f.1.1 i hm),
    fun i hi hm => h.black i hi (f.1.2 i hm),fun i hi hm => h.closed i hi (f.2 i hm)⟩

theorem pack (P : Nat → Prop) (m : Nat) : ∃ s, ∀ i, Has s i ↔ Has m i ∧ P i := by
  classical
  have bs : ∀ l : Nat, ∃ s, ∀ i, Has s i ↔ i < l ∧ Has m i ∧ P i := by
    intro l
    induction l with
    | zero => exact ⟨0,by simp [Has]⟩
    | succ l ih =>
      obtain ⟨s,h⟩ := ih
      by_cases v : Has m l ∧ P l
      · refine ⟨s ||| 2^l,?_⟩
        intro i
        rw [orH,h]
        have t : Has (2^l) i ↔ l = i := by simp [Has,Nat.testBit_two_pow]
        rw [t]
        by_cases e : l = i
        · subst i; simp [v.1,v.2]
        have eq : i < l + 1 ↔ i < l := by omega
        simp [e,eq]
      refine ⟨s,?_⟩
      intro i
      rw [h]
      by_cases e : l = i
      · subst i; simp [v]
      have eq : i < l + 1 ↔ i < l := by omega
      simp [eq]
  obtain ⟨s,h⟩ := bs (m+1)
  refine ⟨s,fun i => ?_⟩
  rw [h]
  exact and_iff_right_of_imp fun v => by
    apply Classical.byContradiction
    intro hn
    have ht : m < 2^i := Nat.lt_of_le_of_lt (by omega) (Nat.lt_two_pow_self (n := i))
    exact Bool.false_ne_true ((Nat.testBit_lt_two_pow ht).symm.trans v.1)

def extend (a : State) (c d : Nat) : State :=
  fun p => a p ∨ ∃ i, Has d i ∧ atCell c i = p

theorem extendAt : extend a c d (atCell c i) ↔ a (atCell c i) ∨ Has d i := by
  simp only [extend]
  exact or_congr_right ⟨fun ⟨j,hj,e⟩ => atCell_inj e ▸ hj,fun h => ⟨i,h,rfl⟩⟩

theorem legalFacts (l : legal k r d) :
    d ≠ 0 ∧ (∀ i, Has d i → (Has r.b i ∧ Has (domain k) i) ∧ Has (safe k) i) ∧
    ∀ i, Has r.w i → Has (domain k) i ∧ Has (safe k) i := by
  simpa only [legal,Bool.and_eq_true,bne_iff_ne,subset,andH,and_assoc] using l

theorem virtualMove (h : Fits k c n a r) (l : legal k r d) :
    Move 5 n a (extend a c d) := by
  obtain ⟨hne,hd,_⟩ := legalFacts l
  refine ⟨fun _ hp => .inl hp,?_,?_⟩
  · obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero hne
    exact ⟨_,extendAt.mpr (.inr hi),(h.black i (hd i hi).1.2 (hd i hi).1.1).2.1⟩
  rintro _ (hp|⟨i,hi,rfl⟩) hn
  · contradiction
  exact h.black i (hd i hi).1.2 (hd i hi).1.1

theorem notUsed (l : legal k r d) (w : Window k c n) (h : Fits k c n a r)
    (hi : Has (domain k) i) (he : Has (r.w ||| edge r.w) i) : ¬a (atCell c i) := by
  intro ha
  rcases (orH ..).mp he with wh|e
  · exact h.white i hi wh (.inl ha)
  obtain ⟨j,_,hj,hadj⟩ := (edgeH (c:=c) (w.bound hi)).mp e
  exact h.white j ((legalFacts l).2.2 j hj).1 hj (.inr ⟨_,ha,hadj.symm⟩)

def Seen (k c : Nat) (r : Frame) (d : Nat) (a z : State) (s : Nat) : Prop :=
  ∀ i, Has s i ↔ Has (scope k r d) i ∧ z (atCell c i) ∧ ¬extend a c d (atCell c i)

theorem protectedWhite (w : Window k c n) (h : Fits k c n a r)
    (l : legal k r d) (hz : Move 5 n (extend a c d) z)
    (hi : Has (domain k) i) (hw : Has r.w i) (hn : ¬Has (edge d) i) : ¬z (atCell c i) := by
  intro hzi
  rcases hz.reach hzi with ha|⟨p,hp,hpa⟩
  · rcases extendAt.mp ha with ha|hd
    · exact h.white _ hi hw (.inl ha)
    · exact h.white _ hi hw (.inr (h.black _ hi ((legalFacts l).2.1 i hd).1.1).2.2)
  rcases hp with hp|⟨j,hj,rfl⟩
  · exact h.white _ hi hw (.inr ⟨_,hp,hpa⟩)
  exact hn ((edgeH (c:=c) (w.bound hi)).mpr
    ⟨j,w.bound ((legalFacts l).2.1 j hj).1.2,hj,hpa⟩)

theorem seenOf (w : Window k c n) (h : Fits k c n a r)
    (l : legal k r d) (hz : Move 5 n (extend a c d) z) (hs : Seen k c r d a z s)
    (hi : Has (domain k) i) (hb : Has r.b i ∨ Has (edge r.w) i ∨ Has (fresh k r d) i)
    (hzi : z (atCell c i)) (hn : ¬extend a c d (atCell c i)) : Has s i := by
  refine (hs i).mpr ⟨?_,hzi,hn⟩
  simp only [scope,diffH,orH,andH]
  refine ⟨⟨?_,hi⟩,?_⟩
  · exact or_assoc.mpr hb
  rintro (hd|⟨hw,he⟩)
  · exact hn (extendAt.mpr (.inr hd))
  exact protectedWhite w h l hz hi hw he hzi

theorem nextFits (w : Window k c n) (h : Fits k c n a r)
    (l : legal k r d) (hz : Move 5 n (extend a c d) z) (hs : Seen k c r d a z s) :
    Fits k c n z (next r d s) := by
  have hit : ∀ i, Has (d ||| s) i → z (atCell c i) := by
    intro i hm
    rcases (orH ..).mp hm with hd|ht
    · exact hz.1 _ (extendAt.mpr (.inr hd))
    exact ((hs i).mp ht).2.1
  have near : ∀ i, Has (domain k) i → Has (edge (d ||| s)) i → Near z (atCell c i) := by
    intro i hi he
    obtain ⟨j,_,hj,ha⟩ := (edgeH (c:=c) (w.bound hi)).mp he
    exact ⟨_,hit j hj,ha⟩
  have mono : ∀ p, Closed a p → Closed z p := by
    rintro p (ha|⟨q,hq,hqp⟩)
    · exact .inl (hz.1 p (.inl ha))
    exact .inr ⟨q,hz.1 q (.inl hq),hqp⟩
  constructor
  · intro i hi hm
    obtain ⟨hw,he⟩ := (diffH ..).mp hm
    have hn : ¬Has (edge d) i := by
      intro e
      obtain ⟨j,hj,hd,ha⟩ := (edgeH (c:=c) (w.bound hi)).mp e
      exact he ((edgeH (c:=c) (w.bound hi)).mpr ⟨j,hj,(orH ..).mpr (.inl hd),ha⟩)
    rintro (hzi|⟨p,hzp,hpi⟩)
    · exact protectedWhite w h l hz hi hw hn hzi
    by_cases ha : a p
    · exact h.white i hi hw (.inr ⟨p,ha,hpi⟩)
    have hp : Inside 5 n p := by
      by_cases hx : extend a c d p
      · exact ((virtualMove h l).2.2 _ hx ha).1
      exact (hz.2.2 _ hzp hx).1
    obtain ⟨j,hj,rfl⟩ := w.neighbor ((legalFacts l).2.2 i hw).2 hp hpi.symm
    apply he
    refine (edgeH (c:=c) (w.bound hi)).mpr ⟨j,w.bound hj,?_,hpi⟩
    rw [orH]
    by_cases hd : Has d j
    · exact .inl hd
    have ee := (edgeH (c:=c) (w.bound hj)).mpr ⟨i,w.bound hi,hw,hpi.symm⟩
    exact .inr (seenOf w h l hz hs hj (.inr (.inl ee)) hzp
      (fun hx => (extendAt.mp hx).elim ha hd))
  · intro i hi hm
    obtain ⟨hb,hn⟩ := (diffH ..).mp hm
    simp only [orH,andH] at hb
    have hu := notUsed l w h (i:=i) hi
    refine ⟨w.inBoard.mp hi,?_,?_⟩
    · intro hzi
      have ha : ¬a (atCell c i) := by
        rcases hb with hb|⟨he,_⟩
        · exact (h.black i hi hb).2.1
        exact hu ((orH ..).mpr he)
      have hx : ¬extend a c d (atCell c i) :=
        fun e => (extendAt.mp e).elim ha (fun hd => hn ((orH ..).mpr (.inl hd)))
      apply hn
      rw [orH]
      right
      apply seenOf w h l hz hs hi _ hzi hx
      rcases hb with hb|⟨hw|he,_⟩
      · exact .inl hb
      · have ed : Has (edge d) i := Classical.byContradiction fun hh =>
          protectedWhite w h l hz hi hw hh hzi
        refine .inr (.inr ?_)
        simp only [fresh,diffH,andH,orH]
        refine ⟨⟨ed,hi⟩,?_⟩
        rintro (hq|hb)
        · exact h.white i hi hw (h.closed i hi hq)
        exact h.white i hi hw (.inr (h.black i hi hb).2.2)
      exact .inr (.inl he)
    rcases hb with hb|⟨_,he⟩
    · obtain ⟨p,hp,ha⟩ := (h.black i hi hb).2.2
      exact ⟨p,hz.1 p (.inl hp),ha⟩
    exact near i hi he
  intro i hi hm
  simp only [next,orH] at hm
  rcases hm with (((hq|hb)|hd)|ht)|he
  · exact mono _ (h.closed i hi hq)
  · exact mono _ (.inr (h.black i hi hb).2.2)
  · exact .inl (hit _ ((orH ..).mpr (.inl hd)))
  · exact .inl (hit _ ((orH ..).mpr (.inr ht)))
  exact .inr (near i hi he)

theorem force (l : legal k r d)
    (reply : ∀ s, sub s (scope k r d) → (s &&& fresh k r d) ≠ 0 → Forces k (next r d s)) :
    Forces k r := by
  intro c n a w h
  apply combine (virtualMove h l)
  intro z hz p hp hx hn
  obtain ⟨q,hq,hqp⟩ := (hz.2.2 p hp hx).2.2
  have hf : ¬Closed a p := by
    rintro (ha|ha)
    · exact hx (.inl ha)
    exact hn ⟨(hz.2.2 p hp hx).1,fun ha => hx (.inl ha),ha⟩
  rcases hq with ha|⟨j,hj,rfl⟩
  · exact False.elim (hf (.inr ⟨_,ha,hqp⟩))
  obtain ⟨i,hi,rfl⟩ := w.neighbor ((legalFacts l).2.1 j hj).2 (hz.2.2 p hp hx).1 hqp
  have freshi : Has (fresh k r d) i := by
    simp only [fresh,diffH,andH,orH]
    refine ⟨⟨(edgeH (c:=c) (w.bound hi)).mpr
      ⟨j,w.bound ((legalFacts l).2.1 j hj).1.2,hj,hqp⟩,hi⟩,?_⟩
    rintro (hq|hb)
    · exact hf (h.closed i hi hq)
    exact hf (.inr (h.black i hi hb).2.2)
  obtain ⟨s,hs⟩ := pack (fun j => z (atCell c j) ∧ ¬extend a c d (atCell c j)) (scope k r d)
  have hsi := seenOf w h l hz hs hi (.inr (.inr freshi)) hp hx
  have hne : s &&& fresh k r d ≠ 0 := by
    have hb := (andH ..).mpr ⟨hsi,freshi⟩
    intro he
    rw [he] at hb
    simp [Has] at hb
  exact reply s (subset.mpr fun j hm => ((hs j).mp hm).1) hne w (nextFits w h l hz hs)

end LinkStones.Seven
