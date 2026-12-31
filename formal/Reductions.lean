import SupportGame

namespace LinkStones.Support.Game
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000
variable {V : Type} (g : Game V) {w b c s t : Region V}

def Live (w b : Region V) := ∀ x, b x → ∃ y, w y ∧ g.edge x y

theorem supported (h : Clear w b) (p : g.P w b) : g.Live w b := by
  intro x hx
  apply Classical.byContradiction
  intro z
  exact g.idle h hx (fun y hy ey => z ⟨y,hy,ey⟩) p

theorem must_take (h : Clear w b) (p : g.P (g.W w s) (g.B w b s))
    {x} (hx : b x) (inside : ∀ y, w y → g.edge x y → g.near s y) : s x := by
  apply Classical.byContradiction
  intro d
  obtain ⟨y,⟨hy,ny⟩,e⟩ :=
    g.supported (g.clear h s) p x (Or.inl ⟨hx,d⟩)
  exact ny (inside y hy e)

/-- Each edge in an old support is covered by a new support lying
inside that old support. Thus every old support is a union of new ones. -/
def Refines (w b c : Region V) :=
  ∀ a, b a → ∀ x, w x → g.edge a x →
    ∃ y, c y ∧ g.edge y x ∧ ∀ z, w z → g.edge y z → g.edge a z

def takeAll (w c s : Region V) (y : V) :=
  c y ∧ ∀ z, w z → g.edge y z → g.near s z

theorem same (r : g.Refines w b c) (m : Move b s) :
    ∀ x, w x → (g.near s x ↔ g.near (g.takeAll w c s) x) := by
  intro x hx
  constructor
  · rintro ⟨a,ha,e⟩
    obtain ⟨y,hy,ey,ly⟩ := r a (m.2 a ha) x hx e
    exact ⟨y,⟨hy, fun z hz f => ⟨a,ha,ly z hz f⟩⟩,ey⟩
  · rintro ⟨y,hy,e⟩
    exact hy.2 x hx e

theorem next (r : g.Refines w b c)
    (eq : ∀ x, w x → (g.near s x ↔ g.near t x)) :
    g.Refines (g.W w s) (g.B w b s) (g.B w c t) := by
  rintro a (⟨ha,_⟩|⟨ha,ea⟩) x ⟨hx,nx⟩ e
  · obtain ⟨y,hy,ey,ly⟩ := r a ha x hx e
    have ny : ¬t y := fun ty => nx ((eq x hx).mpr ⟨y,ty,ey⟩)
    exact ⟨y,.inl ⟨hy,ny⟩,ey,fun z hz => ly z hz.1⟩
  · exact ⟨a,.inr ⟨ha,(eq a ha).mp ea⟩,e,fun _ _ k => k⟩

theorem remains (h : Clear w b) (p : g.P (g.W w s) (g.B w b s))
    (eq : ∀ x, w x → (g.near s x ↔ g.near (g.takeAll w c s) x)) :
    g.Live (g.W w s) (g.B w c (g.takeAll w c s)) := by
  rintro a (⟨ha,nt⟩|⟨ha,e⟩)
  · apply Classical.byContradiction
    intro no
    apply nt
    refine ⟨ha,fun z hz f => ?_⟩
    apply Classical.byContradiction
    exact fun nz => no ⟨z,⟨hz,nz⟩,f⟩
  · exact g.supported (g.clear h s) p a (.inr ⟨ha,(eq a ha).mpr e⟩)

theorem carry (g : Game V) {w b c : Region V} (hb : Clear w b) (hc : Clear w c)
    (r : g.Refines w b c) (q : g.Refines w c b) (l : g.Live w c) (p : g.P w b) :
    g.P w c := by
  apply (g.minimax hc).mpr
  intro s m pc
  let t := g.takeAll w b s
  have eq := g.same q m
  obtain ⟨a,ha⟩ := m.1
  obtain ⟨x,hx,ex⟩ := l a (m.2 a ha)
  have k : g.near s x := ⟨a,ha,ex⟩
  obtain ⟨y,hy,_⟩ := (eq x hx).mp k
  have mt : Move b t := ⟨⟨y,hy⟩,fun _ e => e.1⟩
  have e : g.W w t = g.W w s := by
    funext z
    exact propext (and_congr_right fun hz => not_congr (eq z hz).symm)
  have hr := g.next r (s:=t) (t:=s) (fun z hz => (eq z hz).symm)
  have cl := g.clear hb t
  rw [e] at hr cl
  have lt : count (g.W w s) g.vertices < count w g.vertices :=
    strict (fun _ h => h.1) (fun h => h.2 k) hx (g.covers x)
  apply (g.minimax hb).mp p t mt
  rw [e]
  exact g.carry (g.clear hc s) cl (g.next q eq) hr (g.remains hc pc eq) pc
termination_by count w g.vertices
decreasing_by assumption

theorem redundant (h : Clear w b) (l : g.Live w b)
    (keep : ∀ x, c x → b x) (r : g.Refines w b c) :
    g.P w b ↔ g.P w c := by
  have hc : Clear w c := fun x hx => h x (keep x hx)
  have q : g.Refines w c b := fun a ha _ _ e => ⟨a,keep a ha,e,fun _ _ t => t⟩
  exact ⟨g.carry h hc r q (fun x hx => l x (keep x hx)),g.carry hc h q r l⟩

/-- Retain the vertex itself or one singleton witness for
each of its white neighbours. -/
theorem singletons (h : Clear w b) (l : g.Live w b)
    (keep : ∀ x, c x → b x)
    (r : ∀ a, b a → ¬c a → ∀ x, w x → g.edge a x →
      ∃ y, c y ∧ g.edge y x ∧ ∀ z, w z → g.edge y z → z = x) :
    g.P w b ↔ g.P w c := by
  refine g.redundant h l keep ?_
  intro a ha x hx e
  by_cases i : c a
  · exact ⟨a,i,e,fun _ _ d => d⟩
  obtain ⟨y,hy,ey,sy⟩ := r a ha i x hx e
  exact ⟨y,hy,ey,fun z hz d => (sy z hz d).symm ▸ e⟩

#print axioms must_take
#print axioms same
#print axioms carry
#print axioms redundant
#print axioms singletons
end LinkStones.Support.Game
