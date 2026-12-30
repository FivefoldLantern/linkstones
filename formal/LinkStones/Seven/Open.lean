import LinkStones.Seven.Check

/-! Complete boards: every possible reply to a singleton opening is
recorded as a bit mask, then the same local checker takes over. -/
namespace LinkStones.Seven
open Geometry
set_option maxHeartbeats 2000000

def initial (k j : Nat) : Frame :=
  let o := 2^j
  let b := edge o &&& domain k
  ⟨diff (domain k) (o ||| b), b, o ||| diff full (domain k)⟩

def startCheck (k j : Nat) (p : Proof k) :=
  let r := initial k j
  (0 < k && k ≤ 7 && j < 5*k) && review k r 0 r.b 0 r.b p

variable {k j i : Nat} {x : State}

theorem singleH : Has (2^j) i ↔ j = i := by simp [Has,Nat.testBit_two_pow]

theorem initB (w : Window k 1 k) (hj : Has (domain k) j) (hi : Has (domain k) i) :
    Has (initial k j).b i ↔ Adj (atCell 1 j) (atCell 1 i) := by
  change Has (edge (2^j) &&& domain k) i ↔ _
  rw [andH,edgeH (c:=1) (w.bound hi),and_iff_left hi]
  constructor
  · rintro ⟨q,_,hm,ha⟩
    exact singleH.mp hm ▸ ha
  intro h
  exact ⟨j,w.bound hj,singleH.mpr rfl,h⟩

theorem start (k j : Nat) (p : Proof k) (h : startCheck k j p) :
    Opening 5 k (atCell 1 j) := by
  simp only [startCheck,Bool.and_eq_true,decide_eq_true_eq] at h
  have eh : width k = k := by simp [width,Nat.ne_of_gt h.1.1.1]
  have w : Window k 1 k := ⟨Nat.le_refl _,by omega,h.1.1.2,fun _ => rfl⟩
  have hj : Has (domain k) j := by rw [domainH,eh]; exact h.1.2
  refine ⟨w.inBoard.mp hj,Losing.intro ?_⟩
  intro x hx
  obtain ⟨s,hs⟩ := pack (fun i => x (atCell 1 i) ∧ atCell 1 i ≠ atCell 1 j) (domain k)
  have bx : ∀ i, Has s i → Has (initial k j).b i := by
    intro i ht
    obtain ⟨hi,hi',he⟩ := (hs i).mp ht
    obtain ⟨q,hq,ha⟩ := (hx.2.2 _ hi' he).2.2
    change q = atCell 1 j at hq
    subst q
    exact (initB w hj hi).mpr ha
  have ne : s &&& (initial k j).b ≠ 0 := by
    obtain ⟨q,hq,hn⟩ := hx.2.1
    have hp := (hx.2.2 q hq hn).1
    obtain ⟨i,hi,rfl⟩ := w.cover hp hp.2.2.1
    have ht := (hs i).mpr ⟨hi,hq,hn⟩
    have hm := (andH ..).mpr ⟨ht,bx i ht⟩
    intro e
    rw [e] at hm
    simp [Has] at hm
  apply reviewSound p h.2 (by simp [sub]) (subset.mpr bx) ne w
  have occupied : ∀ i, Has (domain k) i → (x (atCell 1 i) ↔ j = i ∨ Has s i) := by
    intro i hi
    rw [hs]
    constructor
    · intro hxi
      by_cases e : j = i
      · exact .inl e
      exact .inr ⟨hi,hxi,fun he => e (atCell_inj he).symm⟩
    rintro (rfl|⟨_,hxi,_⟩)
    · exact hx.1 _ rfl
    exact hxi
  have near : ∀ i, Has (domain k) i →
      (Near x (atCell 1 i) ↔ Has (initial k j).b i ∨ Has (edge s) i) := by
    intro i hi
    rw [initB w hj hi,edgeH (c:=1) (w.bound hi)]
    constructor
    · rintro ⟨q,hq,ha⟩
      by_cases he : q = atCell 1 j
      · subst q; exact .inl ha
      have hp := (hx.2.2 q hq he).1
      obtain ⟨t,ht,rfl⟩ := w.cover hp hp.2.2.1
      exact .inr ⟨t,w.bound ht,(hs t).mpr ⟨ht,hq,he⟩,ha⟩
    rintro (ha|⟨t,_,ht,ha⟩)
    · exact ⟨_,hx.1 _ rfl,ha⟩
    exact ⟨_,((hs t).mp ht).2.1,ha⟩
  have anti : ∀ i, Has (domain k) i → Has (initial k j).b i → j ≠ i := by
    intro i hi hb he
    have ht := (initB w hj hi).mp hb
    subst i
    unfold Adj at ht
    omega
  constructor
  · intro i hi hm
    obtain ⟨hw,hn⟩ := (diffH ..).mp hm
    have hw' : ¬(j = i ∨ Has (initial k j).b i) := by
      simpa only [initial,orH,singleH] using ((diffH ..).mp hw).2
    simp only [Nat.zero_or] at hn
    unfold Closed
    rw [occupied i hi,near i hi]
    have := bx i
    grind
  · intro i hi hm
    obtain ⟨hb,hn⟩ := (diffH ..).mp hm
    simp only [orH,andH,Nat.zero_or] at hb hn
    refine ⟨w.inBoard.mp hi,?_,?_⟩
    · rw [occupied i hi]
      rintro (e|ht)
      · subst i
        have nb := anti _ hj
        have nbw : ¬Has (initial k j).w j := by
          simp only [initial,diffH,orH,singleH]
          simp
        have new : ¬Has (edge (initial k j).w) j := by
          intro he
          obtain ⟨t,_,ht,ha⟩ := (edgeH (c:=1) (w.bound hj)).mp he
          obtain ⟨hd,hn⟩ := (diffH ..).mp ht
          exact hn ((orH ..).mpr (.inr ((initB w hj hd).mpr ha.symm)))
        exact hb.elim (fun h => nb h rfl) (fun h => h.1.elim nbw new)
      exact hn ht
    rw [near i hi]
    exact hb.imp_right And.right
  intro i hi hm
  simp only [next,Nat.zero_or,Nat.or_zero,orH] at hm
  unfold Closed
  rw [occupied i hi,near i hi]
  rcases hm with ((hq|hb)|ht)|he
  · simp only [initial,orH,singleH,diffH] at hq
    exact .inl (.inl (hq.resolve_right (fun u => u.2 hi)))
  · exact .inr (.inl hb)
  · exact .inl (.inr ht)
  exact .inr (.inr he)

end LinkStones.Seven
