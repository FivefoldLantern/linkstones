import LinkStones.Four.Grid

/-! An involution of the rectangle induces a bijection on arbitrary
simultaneous moves, so it preserves the outcome of an opening. -/
namespace LinkStones.Four.Atlas
open Geometry

private structure Symmetry (m n : Nat) where
  f : Cell → Cell
  inside : ∀ {p}, Inside m n p → Inside m n (f p)
  twice : ∀ {p}, Inside m n p → f (f p) = p
  adjacent : ∀ {p q}, Inside m n p → Inside m n q → Adj p q → Adj (f p) (f q)

variable {m n : Nat} {a x : State} {p : Cell}

private def image (s : Symmetry m n) (a : State) : State := fun q => ∃ p, a p ∧ s.f p = q

private theorem image_valid (s : Symmetry m n) (ha : Valid m n a) :
    Valid m n (image s a) := by
  rintro _ ⟨b,hb,rfl⟩
  exact s.inside (ha b hb)

private theorem twice (s : Symmetry m n) (ha : Valid m n a) : image s (image s a) = a := by
  funext q
  apply propext
  constructor
  · rintro ⟨_,⟨b,hb,rfl⟩,rfl⟩
    rwa [s.twice (ha b hb)]
  exact fun h => ⟨_,⟨q,h,rfl⟩,s.twice (ha _ h)⟩

private theorem image_move (s : Symmetry m n) (ha : Valid m n a) (hx : Move m n a x) :
    Move m n (image s a) (image s x) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨b,hb,rfl⟩
    exact ⟨_,hx.1 b hb,rfl⟩
  · obtain ⟨b,hb,ne⟩ := hx.2.1
    refine ⟨_,⟨b,hb,rfl⟩,?_⟩
    rintro ⟨q,hq,eq⟩
    have eq' := congrArg s.f eq
    rw [s.twice (ha _ hq),s.twice (hx.valid ha _ hb)] at eq'
    exact ne (eq' ▸ hq)
  · rintro _ ⟨b,hb,rfl⟩ ne
    obtain ⟨ib,_,q,hq,adj⟩ := hx.2.2 b hb (fun h => ne ⟨_,h,rfl⟩)
    exact ⟨s.inside ib,ne,_,⟨q,hq,rfl⟩,s.adjacent (ha q hq) ib adj⟩

private theorem preserve (s : Symmetry m n) (ha : Valid m n a) (h : Losing m n a) :
    Losing m n (image s a) := by
  induction h using Losing.rec (motive_2 := fun x _ => Valid m n x → Winning m n (image s x))
  · rename_i f ih
    apply Losing.intro
    intro y hy
    have v := image_valid s ha
    have back := image_move s v hy
    rw [twice s ha] at back
    have w := ih _ back (back.valid ha)
    rwa [twice s (hy.valid v)] at w
  · rename_i step
    intro _ ih v
    exact ⟨_,image_move s v step,ih (step.valid v)⟩

private theorem transport (s : Symmetry m n) (h : Opening m n p) :
    Opening m n (s.f p) := by
  have v : Valid m n (fun q => q = p) := by rintro _ rfl; exact h.1
  have e : image s (fun q => q = p) = fun q => q = s.f p := by
    funext q
    simp [image,eq_comm]
  exact ⟨s.inside h.1,e ▸ preserve s v h.2⟩

private def axis (m n : Nat) (rows : Bool) : Symmetry m n where
  f p := if rows then (m+1-p.1,p.2) else (p.1,n+1-p.2)
  inside := by intro p h; cases rows <;> simp [Inside] at * <;> omega
  twice := by
    intro p h
    cases rows <;> apply Prod.ext <;> simp [Inside] at * <;> omega
  adjacent := by intro p q hp hq h; cases rows <;> simp [Inside,Adj] at * <;> omega

theorem symmetry (rows : Bool) (i : Inside m n p) :
    Opening m n p ↔ Opening m n (if rows then (m+1-p.1,p.2) else (p.1,n+1-p.2)) := by
  let s := axis m n rows
  refine ⟨transport s,fun h => ?_⟩
  change Opening m n (s.f p) at h
  have b := transport s h
  rwa [s.twice i] at b

end LinkStones.Four.Atlas
