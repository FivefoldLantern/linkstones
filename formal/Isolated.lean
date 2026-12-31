import SupportGame

namespace LinkStones.Support.Game
set_option maxHeartbeats 1000000
variable {V : Type} (g : Game V) {w b s f : Region V}

def Fixed (w f : Region V) :=
  ∀ x, f x → w x ∧ ∀ y, w y → ¬g.edge x y
def kept (b f : Region V) (x : V) := b x ∧ ¬g.near f x
def away (w f : Region V) (x : V) := w x ∧ ¬f x

theorem safe (h : Clear w b) (e : g.Fixed w f) (m : Move b s)
    (p : g.P (g.W w s) (g.B w b s)) : Move (g.kept b f) s := by
  refine ⟨m.1,fun x hx => ⟨m.2 x hx,?_⟩⟩
  rintro ⟨z,hz,t⟩
  have a : g.B w b s z := .inr ⟨(e z hz).1,x,hx,g.symm t⟩
  exact g.idle (g.clear h s) a (fun y hy => (e z hz).2 y hy.1) p

theorem preserved (e : g.Fixed w f) (m : Move (g.kept b f) s) :
    g.Fixed (g.W w s) f := by
  refine fun z hz => ⟨⟨(e z hz).1,?_⟩, fun y hy => (e z hz).2 y hy.1⟩
  rintro ⟨x,hx,t⟩
  exact (m.2 x hx).2 ⟨z,hz,g.symm t⟩

theorem commute (e : g.Fixed w f) (m : Move (g.kept b f) s) :
    g.W (away w f) s = away (g.W w s) f ∧
    g.B (away w f) (g.kept b f) s = g.kept (g.B w b s) f := by
  have d : ∀ x, w x → ¬g.near f x := by
    rintro x hx ⟨z,hz,t⟩
    exact (e z hz).2 x hx t
  have a : ∀ x, f x → ¬g.near s x := fun x hx => (g.preserved e m x hx).1.2
  constructor
  · funext x
    apply propext
    simp only [W,away]
    grind
  · funext x
    apply propext
    have := d x
    have := a x
    simp only [B,away,kept]
    grind

theorem isolated (g : Game V) {w b f : Region V} (h : Clear w b) (e : g.Fixed w f) :
    g.P w b ↔ g.P (away w f) (g.kept b f) := by
  have cl : Clear (away w f) (g.kept b f) := fun x y t => h x y.1 t.1
  have step : ∀ s, Move (g.kept b f) s →
      (g.P (g.W w s) (g.B w b s) ↔ g.P (g.W (away w f) s) (g.B (away w f) (g.kept b f) s)) := by
    intro s m
    have hs : Move b s := ⟨m.1,fun x hx => (m.2 x hx).1⟩
    have dec := g.decreases h hs
    rw [(g.commute e m).1,(g.commute e m).2]
    exact g.isolated (g.clear h s) (g.preserved e m)
  rw [g.minimax h,g.minimax cl]
  constructor
  · intro p s m d
    exact p s ⟨m.1,fun x hx => (m.2 x hx).1⟩ ((step s m).mpr d)
  intro p s m d
  have r := g.safe h e m d
  exact p s r ((step s r).mp d)
termination_by g.measure w b
decreasing_by assumption

#print axioms safe
#print axioms preserved
#print axioms commute
#print axioms isolated
end LinkStones.Support.Game
