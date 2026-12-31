import JoinRecords
import SupportGame

namespace LinkStones.Port
set_option maxHeartbeats 2000000
variable {α : Type}
def solo (t : Side α) : Prop := ∀ y, y ∈ sons t → ¬solo y
termination_by sizeOf t
decreasing_by exact smaller (by assumption)

theorem option {t : Side α} (e : ¬solo t) : ∃ u ∈ sons t, solo u := by
  apply Classical.byContradiction
  intro k
  rw [solo] at e
  exact e (fun u i l => k ⟨u,i,l⟩)

/-- Any number of components follows by grouping two at a time.
The loss recursion admits a move on the left, the right, or both. -/
theorem selective (s t : Side α) :
    loss (fun _ _ => False) s t ↔ solo s ∧ solo t := by
  rw [loss]
  constructor
  · intro h
    by_cases a : solo s
    · by_cases b : solo t
      · exact ⟨a,b⟩
      obtain ⟨y,hy,p⟩ := option b
      exact (h.2.2.1 y hy ((selective s y).mpr ⟨a,p⟩)).elim
    obtain ⟨x,hx,q⟩ := option a
    by_cases b : solo t
    · exact (h.2.1 x hx ((selective x t).mpr ⟨q,b⟩)).elim
    obtain ⟨y,hy,p⟩ := option b
    exact (h.2.2.2 x hx y hy ((selective x y).mpr ⟨q,p⟩)).elim
  · rintro ⟨a,b⟩
    rw [solo] at a b
    exact ⟨id,fun u i k => a u i ((selective u t).mp k).1,
      fun v i k => b v i ((selective s v).mp k).2,
      fun u i v j k => a u i ((selective u v).mp k).1⟩
termination_by sizeOf s + sizeOf t
decreasing_by all_goals first | exact Nat.add_lt_add_right (smaller (by assumption)) _
                              | exact Nat.add_lt_add_left (smaller (by assumption)) _
                              | exact Nat.add_lt_add (smaller (by assumption)) (smaller (by assumption))

theorem exposed_zero {s t : Side White} {u v : Side Black}
    (hu : u ∈ (label s).H) (zu : black u = some zero)
    (hv : v ∈ (label t).G) (raw : ¬(label v).bad)
    (whole : sons v ⊆ (label t).G) : ¬loss whiteEnd s t := by
  intro e
  rw [loss] at e
  apply e.1
  right; right; left
  by_cases d : deleted v
  · exact ⟨u,hu,v,hv,(delete_zero zu v).mpr d⟩
  apply Classical.byContradiction
  intro k
  apply d
  rw [deleted]
  exact ⟨raw,fun y hy p => k ⟨u,hu,y,whole hy,(delete_zero zu y).mpr p⟩⟩

def channels (nonempty exposes : Bool) : Bool × Bool × Bool :=
  (true, nonempty && exposes, nonempty && !exposes)

theorem choices_table :
    channels false false = (true,false,false) ∧
    channels true false = (true,false,true) ∧
    channels true true = (true,true,false) := by decide

#print axioms selective
#print axioms exposed_zero
#print axioms choices_table
end LinkStones.Port

namespace LinkStones.Support.Game
variable {V : Type} (g : Game V) {w b s : Region V}

theorem combine (h : Clear w b) (m : Move b s)
    (reply : ∀ t, Move (g.B w b s) t → (∃ x, t x ∧ w x ∧ g.near s x) →
      ¬g.P (g.W (g.W w s) t) (g.B (g.W w s) (g.B w b s) t)) : ¬g.P w b := by
  intro p
  obtain ⟨t,hs,hp⟩ := g.winning (g.clear h s) ((g.minimax h).mp p s m)
  have no : ¬∃ x, t x ∧ w x ∧ g.near s x := fun e => reply t hs e hp
  let u := fun x => s x ∨ t x
  have bt : ∀ x, t x → b x ∧ ¬s x :=
    fun x tx => (hs.2 x tx).resolve_right (fun k => no ⟨x,tx,k⟩)
  have mu : Move b u :=
    ⟨m.1.imp (fun _ hx => Or.inl hx),fun x i => i.elim (m.2 x) (fun k => (bt x k).1)⟩
  have ne : ∀ x, g.near u x ↔ g.near s x ∨ g.near t x := by
    intro x
    constructor
    · rintro ⟨a,sa|ta,e⟩
      · exact .inl ⟨a,sa,e⟩
      · exact .inr ⟨a,ta,e⟩
    · rintro (⟨a,sa,e⟩|⟨a,ta,e⟩)
      · exact ⟨a,.inl sa,e⟩
      · exact ⟨a,.inr ta,e⟩
  have we : g.W w u = g.W (g.W w s) t := by
    funext x
    simp only [W,ne,not_or,and_assoc]
  have be : g.B w b u = g.B (g.W w s) (g.B w b s) t := by
    funext x
    apply propext
    have nx : ¬(t x ∧ w x ∧ g.near s x) := fun k => no ⟨x,k⟩
    simp only [B,W,ne]
    unfold u
    grind
  apply (g.minimax h).mp p u mu
  rwa [we,be]

#print axioms combine
end LinkStones.Support.Game
