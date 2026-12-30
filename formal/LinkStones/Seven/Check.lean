import LinkStones.Seven.Virtual

/-! A reply certificate splits an interval of possible opposing moves by
one bit at a time. A leaf may cite a previously checked position, exhibit
a playable stone that opens nothing, or exclude fresh hits entirely.
Both children of every split are checked in the Lean kernel. -/
namespace LinkStones.Seven
open Geometry
set_option maxHeartbeats 2000000

variable {k c n i j d s lo hi : Nat} {a : State} {r t : Frame}

def conservative (r : Frame) (d lo hi : Nat) : Frame :=
  let a := edge (d ||| lo)
  ⟨diff r.w (edge (d ||| hi)), diff (r.b ||| ((r.w ||| edge r.w) &&& a)) (d ||| hi),
    r.q ||| r.b ||| d ||| lo ||| a⟩

theorem edgeMono {m n i : Nat} (h : ∀ j, Has m j → Has n j)
    (hm : Has (edge m) i) : Has (edge n) i := by
  have hi : i < 35 := (fullH _).mp ((andH ..).mp hm).2
  obtain ⟨j,hj,hb,ha⟩ := (edgeH (c:=1) hi).mp hm
  exact (edgeH (c:=1) hi).mpr ⟨j,hj,h j hb,ha⟩

theorem conservativeCovers (l : sub lo s) (u : sub s hi) :
    Covers (next r d s) (conservative r d lo hi) := by
  have e₁ : ∀ j, Has (edge (d ||| lo)) j → Has (edge (d ||| s)) j := by
    intro i
    apply edgeMono
    simp only [orH]
    exact fun j h => h.imp_right ((subset.mp l) j)
  have e₂ : ∀ j, Has (edge (d ||| s)) j → Has (edge (d ||| hi)) j := by
    intro i
    apply edgeMono
    simp only [orH]
    exact fun j h => h.imp_right ((subset.mp u) j)
  simp only [Covers, Bool.and_eq_true,subset,next,conservative,diffH,andH,orH] at *
  grind

inductive Proof (k : Nat) where
  | skip
  | stone (d : Nat)
  | ref {t : Frame} (h : Forces k t)
  | branch (i : Nat) (yes no : Proof k)

def isolated (k : Nat) (g : Frame) (d : Nat) :=
  d != 0 && sub d (g.b &&& domain k &&& safe k) &&
    sub (edge d &&& domain k) (g.q ||| g.b)

theorem isolatedWins (h : isolated k t d) : Forces k t := by
  simp only [isolated,Bool.and_eq_true,subset] at h
  have hw : Forces k ⟨0,t.b,t.q⟩ := by
    apply force (d:=d)
    · simp only [legal,Bool.and_eq_true,subset]
      exact ⟨h.1,by simp [Has]⟩
    intro s _ hn
    exfalso
    apply hn
    apply Nat.eq_of_testBit_eq
    intro i
    have nh : ¬Has (s &&& fresh k ⟨0,t.b,t.q⟩ d) i := by
      simp only [fresh,andH,diffH]
      exact fun u => u.2.2 (h.2 i ((andH ..).mpr u.2.1))
    simpa [Has] using nh
  intro c n a w ha
  exact hw w ⟨by simp [Has],ha.black,ha.closed⟩

def review (k : Nat) (r : Frame) (d f lo hi : Nat) : Proof k → Bool
  | .skip => hi &&& f == 0
  | .stone x => isolated k (conservative r d lo hi) x
  | .ref (t:=t) _ => Covers (conservative r d lo hi) t
  | .branch i y n =>
    review k r d f (lo ||| (2^i)) hi y && review k r d f lo (diff hi (2^i)) n

theorem reviewSound {f : Nat} (p : Proof k) (h : review k r d f lo hi p)
    (l : sub lo s) (u : sub s hi) (hf : s &&& f ≠ 0) : Forces k (next r d s) := by
  induction p generalizing lo hi with
  | skip =>
    simp only [review,beq_iff_eq] at h
    obtain ⟨i,hi⟩ := Nat.exists_testBit_of_ne_zero hf
    have v := (andH ..).mp hi
    have v' := (andH ..).mpr ⟨subset.mp u i v.1,v.2⟩
    rw [h] at v'
    simp [Has] at v'
  | stone x =>
    intro c n a w ha
    exact isolatedWins (show isolated k (conservative r d lo hi) x from h)
      w (ha.weaken (conservativeCovers l u))
  | ref h' =>
    intro c n a w ha
    exact h' w ((ha.weaken (conservativeCovers l u)).weaken h)
  | branch i y no yh nh =>
    simp only [review,Bool.and_eq_true] at h
    by_cases v : Has s i
    · apply yh h.1 _ u
      rw [subset]
      intro j hj
      rcases (orH ..).mp hj with hh | hh
      · exact subset.mp l j hh
      have eq : i = j := by simpa [Has,Nat.testBit_two_pow] using hh
      exact eq ▸ v
    apply nh h.2 l
    rw [subset]
    intro j hj
    refine (diffH ..).mpr ⟨subset.mp u j hj,?_⟩
    intro hh
    have eq : i = j := by simpa [Has,Nat.testBit_two_pow] using hh
    exact v (eq ▸ hj)

def checked (k : Nat) (r : Frame) (d : Nat) (p : Proof k) :=
  legal k r d && review k r d (fresh k r d) 0 (scope k r d) p

theorem certify (d : Nat) (p : Proof k) (h : checked k r d p) : Forces k r := by
  simp only [checked,Bool.and_eq_true] at h
  apply force h.1
  intro s u hf
  exact reviewSound p h.2 (by simp [sub]) u hf

end LinkStones.Seven
