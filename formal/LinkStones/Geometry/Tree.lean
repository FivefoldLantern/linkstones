import LinkStones.Geometry.Five

namespace LinkStones.Geometry

/-- Coordinates in the order of the residues 0, 1, 2, 3, 4, 5. -/
def fiveCell (n : Nat) : Cell :=
  match n % 6 with
  | 0 => (1,2)
  | 1 => (3,3)
  | 2 => (2,1)
  | 3 => (3,1)
  | 4 => (2,1)
  | _ => (1,1)

theorem five_table (bottom : BottomTail) (short : ShortCases) (n : Nat) (hn : 5 ≤ n) :
    Opening 5 n (fiveCell n) := by
  have tail := tail_of_bottom bottom
  have residues : n%6=0 ∨ n%6=1 ∨ n%6=2 ∨ n%6=3 ∨ n%6=4 ∨ n%6=5 := by omega
  unfold fiveCell
  rcases residues with r|r|r|r|r|r <;> rw [r]
  · by_cases e : n = 6
    · subst n; exact short.six
    exact five_zero tail (k := n/6-2) (by omega)
  · exact family_E (h := 3) (by decide) hn rfl r
  · exact family_D (h := 3) (by decide) hn rfl r
  · exact family_C (h := 3) (by decide) hn rfl r
  · exact five_four tail (k := n/6-1) (by omega)
  · have e : n = (n/6+1)*(5+1)-1 := by omega
    change Opening 5 n (1,1)
    exact e.symm ▸ family_A (r := 1) (m := 5) (j := 0) (t := n/6+1)
      (by decide) (by decide) (by omega)

namespace Tree

/-! A rooted tree is represented by its parent map. Every nonroot vertex
has exactly one parent, at depth one less. The value of the parent map
at the root is irrelevant. Edges are the undirected parent-child pairs.
The list covers the entire vertex type and need not be duplicate-free. -/
structure Rooted (α : Type) where
  vertices : List α
  complete : ∀ v, v ∈ vertices
  root : α
  parent : α → α
  depth : α → Nat
  zero : depth root = 0
  step : ∀ v, v ≠ root → depth v = depth (parent v) + 1
  height : Nat
  bound : ∀ v, depth v ≤ height

variable {α : Type} (t : Rooted α)

def Child (v w : α) : Prop := w ≠ t.root ∧ t.parent w = v
def Edge (v w : α) : Prop := Child t v w ∨ Child t w v

def Adj (p q : α × α) : Prop :=
  (Edge t p.1 q.1 ∧ p.2 = q.2) ∨ (p.1 = q.1 ∧ Edge t p.2 q.2)

abbrev Position (α : Type) := α × α → Prop
def Near (a : Position α) (p : α × α) : Prop := ∃ q, a q ∧ Adj t q p

/-- The successor can add any nonempty set of cells. All additions
must touch the occupied set as it was at the start of this turn. -/
def Move (a x : Position α) : Prop :=
  (∀ p, a p → x p) ∧ (∃ p, x p ∧ ¬a p) ∧ ∀ p, x p → ¬a p → Near t a p

def cells := t.vertices.flatMap fun v => t.vertices.map fun w => (v,w)

open Classical in
noncomputable def emptyCells (a : Position α) :=
  (cells t).filter (fun p => decide (¬a p))

variable {t} {a x y : Position α} {v w : α}

open Classical in
theorem decreases (h : Move t a x) :
    (emptyCells t x).length < (emptyCells t a).length := by
  have sub : (emptyCells t x).Sublist (emptyCells t a) := by
    have e : (emptyCells t a).filter (fun p => decide (¬x p)) = emptyCells t x := by
      unfold emptyCells
      rw [List.filter_filter]
      apply List.filter_congr
      intro p _
      have := h.1 p
      simp
      grind
    rw [← e]
    exact List.filter_sublist
  apply Nat.lt_of_not_ge
  intro ge
  obtain ⟨p,hx,ha⟩ := h.2.1
  have mem : p ∈ cells t := List.mem_flatMap.mpr
    ⟨p.1,t.complete _,List.mem_map.mpr ⟨p.2,t.complete _,rfl⟩⟩
  have hmem : p ∈ emptyCells t a := by simp [emptyCells,mem,ha]
  rw [← sub.eq_of_length_le ge] at hmem
  simp [emptyCells,hx] at hmem

/-- Usual normal play, with a finite rank independently of how many
cells are taken on one turn. -/
def Losing (t : Rooted α) (a : Position α) : Prop :=
  ∀ x, Move t a x → ¬ Losing t x
termination_by (emptyCells t a).length
decreasing_by exact decreases (by assumption)

def Winning (t : Rooted α) (x : Position α) : Prop :=
  ∃ y, Move t x y ∧ Losing t y

theorem winning_iff : Winning t x ↔ ¬Losing t x := by
  unfold Winning
  rw [Losing]
  exact ⟨fun ⟨y,h,l⟩ w => w y h l, fun w =>
    Classical.byContradiction fun hn => w fun y h l => hn ⟨y,h,l⟩⟩

def Put (a : Position α) (p : α × α) : Position α := fun q => a q ∨ q = p

theorem combine {p : α × α} (hn : ¬x p) (hp : Near t x p)
    (hits : ∀ z, Move t (Put x p) z → ∀ q, z q → Adj t p q → ¬Near t x q →
      Winning t z) : Winning t x := by
  have step : Move t x (Put x p) := by
    refine ⟨fun _ h => .inl h,⟨p,.inr rfl,hn⟩,?_⟩
    rintro q (h|rfl) ne
    · exact (ne h).elim
    exact hp
  by_cases l : Losing t (Put x p)
  · exact ⟨_,step,l⟩
  obtain ⟨z,mz,lz⟩ := winning_iff.mpr l
  refine ⟨_,⟨fun q h => mz.1 q (.inl h),⟨p,mz.1 p (.inr rfl),hn⟩,?_⟩,lz⟩
  intro q hq nq
  by_cases old : Put x p q
  · exact step.2.2 q old nq
  obtain ⟨b,hb|rfl,ad⟩ := mz.2.2 q hq old
  · exact ⟨_,hb,ad⟩
  exact Classical.byContradiction fun no => winning_iff.mp (hits z mz q hq ad no) lz



theorem Child.depth (h : Child t v w) : t.depth w = t.depth v + 1 := by
  rw [t.step w h.1,h.2]

theorem Edge.step (h : Edge t v w) : t.depth w ≤ t.depth v + 1 := by
  rcases h with h|h <;> have := h.depth <;> omega

/-- An attack touching a child edge specifies a possible next marker.
When multiple branches are attacked, it suffices to choose any one. -/
def Front (t : Rooted α) (v : α) (q : α × α) : Prop :=
  ∃ w, Child t v w ∧ (q = (v,w) ∨ q = (w,v))

theorem classify {q : α × α} (ad : Adj t (v,v) q) :
    Front t v q ∨ ∃ u, Child t u v ∧ Adj t (u,u) q := by
  rcases q with ⟨i,j⟩
  change (Edge t v i ∧ v = j) ∨ (v = i ∧ Edge t v j) at ad
  rcases ad with ⟨h|h,rfl⟩|⟨rfl,h|h⟩
  · exact .inl ⟨_,h,.inr rfl⟩
  · exact .inr ⟨_,h,.inr ⟨rfl,.inl h⟩⟩
  · exact .inl ⟨_,h,.inl rfl⟩
  · exact .inr ⟨_,h,.inl ⟨.inl h,rfl⟩⟩

def Bounded (t : Rooted α) (a : Position α) (v : α) : Prop :=
  ∀ p, a p → t.depth p.1 ≤ t.depth v ∧ t.depth p.2 ≤ t.depth v

/-- One attack advances at most one coordinate. The next diagonal marker
is still empty even when the attack uses every legal extra cell. -/
theorem progress (bound : Bounded t a v) (mx : Move t a x) (child : Child t v w) :
    ¬x (w,w) ∧ Bounded t (Put x (w,w)) w := by
  have dw := child.depth
  have step : ∀ p, x p → t.depth p.1 ≤ t.depth w ∧ t.depth p.2 ≤ t.depth w ∧
      (t.depth p.1 ≤ t.depth v ∨ t.depth p.2 ≤ t.depth v) := by
    intro p hp
    by_cases ha : a p
    · have := bound p ha; omega
    obtain ⟨q,hq,ad⟩ := mx.2.2 p hp ha
    have b := bound q hq
    rcases ad with ⟨e,eq⟩|⟨eq,e⟩
    · have := e.step
      rw [eq] at b
      omega
    · have := e.step
      rw [eq] at b
      omega
  constructor
  · intro h
    have hh := (step _ h).2.2
    simp at hh
    omega
  rintro p (hp|rfl)
  · exact ⟨(step _ hp).1,(step _ hp).2.1⟩
  exact ⟨Nat.le_refl _,Nat.le_refl _⟩

theorem branch {a x : Position α} {v : α}
    (stone : a (v,v)) (bound : Bounded t a v) (mx : Move t a x)
    (hit : ∃ q, x q ∧ Front t v q) : Winning t x := by
  obtain ⟨q,hq,w,child,eq⟩ := hit
  obtain ⟨empty,next⟩ := progress bound mx child
  have near : Near t x (w,w) := by
    refine ⟨_,hq,?_⟩
    rcases eq with rfl|rfl
    · exact .inl ⟨.inl child,rfl⟩
    · exact .inr ⟨rfl,.inl child⟩
  apply combine empty near
  intro z mz b hb ad fresh
  rcases classify ad with front|⟨u,prev,adj⟩
  · exact branch (.inr rfl) next mz ⟨b,hb,front⟩
  · have same : u = v := prev.2.symm.trans child.2
    subst u
    exact (fresh ⟨_,mx.1 _ stone,adj⟩).elim
termination_by t.height - t.depth v
decreasing_by
  have := t.bound w
  have := child.depth
  omega

/-- The Cartesian square of a finite tree admits the root-pair opening,
for every choice of root. -/
theorem root_opening (t : Rooted α) :
    Losing t (fun p => p = (t.root,t.root)) := by
  rw [Losing]
  intro x mx
  apply winning_iff.mp
  have init : Bounded t (fun p => p = (t.root,t.root)) t.root := by
    rintro p rfl
    exact ⟨Nat.le_refl _,Nat.le_refl _⟩
  apply branch (a := fun p => p = (t.root,t.root)) rfl init mx
  obtain ⟨q,hq,ne⟩ := mx.2.1
  obtain ⟨b,rfl,ad⟩ := mx.2.2 _ hq ne
  rcases classify ad with front|⟨_,prev,_⟩
  · exact ⟨_,hq,front⟩
  · exact (prev.1 rfl).elim

end Tree
end LinkStones.Geometry
