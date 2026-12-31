import Std

/-! Gluing one-vertex interfaces, independently of the strip engine.
The side tree unfolds all private moves that preserve the colour of the
port. A tag describes ways of taking a black port or exposing a white one.
The two sides can be idle separately, but cannot both be idle. -/
namespace LinkStones.Port
set_option maxHeartbeats 2000000
set_option maxRecDepth 10000

inductive Side (α : Type) where
  | node (tag : α) (children : List (Side α))

variable {α β : Type}

def label : Side α → α | .node a _ => a
def sons : Side α → List (Side α) | .node _ l => l

theorem smaller [SizeOf α] {x y : Side α} (h : y ∈ sons x) : sizeOf y < sizeOf x := by
  cases x with
  | node a c =>
    have := List.sizeOf_lt_of_mem h
    simp only [sons] at this
    simp only [Side.node.sizeOf_spec]
    omega

def loss (E : α → α → Prop) (s t : Side α) : Prop :=
  ¬ E (label s) (label t) ∧
  (∀ u, u ∈ sons s → ¬loss E u t) ∧
  (∀ v, v ∈ sons t → ¬loss E s v) ∧
  ∀ u, u ∈ sons s → ∀ v, v ∈ sons t → ¬loss E u v
termination_by sizeOf s + sizeOf t
decreasing_by all_goals first | exact Nat.add_lt_add_right (smaller (by assumption)) _
                              | exact Nat.add_lt_add_left (smaller (by assumption)) _
                              | exact Nat.add_lt_add (smaller (by assumption)) (smaller (by assumption))

def test (E : α → α → Prop) : Option (Side α) → Option (Side α) → Prop
  | some s, some t => loss E s t
  | _,_ => False

def Dominates (E : α → α → Prop) (s y : Side α) : Prop :=
  y ∈ sons s ∧ (∀ z, z ∈ sons y → z ∈ sons s) ∧
  (∀ a, E (label y) a → E (label s) a) ∧ (∀ a, E a (label y) → E a (label s))

theorem prune_left {E : α → α → Prop} {s y : Side α} (h : Dominates E s y) (t) :
    ¬loss E s t := by
  intro e
  rw [loss] at e
  apply e.2.1 y h.1
  rw [loss]
  exact ⟨fun k => e.1 (h.2.2.1 _ k), fun u hu => e.2.1 u (h.2.1 u hu),
    e.2.2.2 y h.1, fun u hu => e.2.2.2 u (h.2.1 u hu)⟩

theorem prune_right {E : α → α → Prop} {s y : Side α} (h : Dominates E s y) (t) :
    ¬loss E t s := by
  intro e
  rw [loss] at e
  apply e.2.2.1 y h.1
  rw [loss]
  exact ⟨fun k => e.1 (h.2.2.2 _ k), fun u hu => e.2.2.2 u hu y h.1,
    fun v hv => e.2.2.1 v (h.2.1 v hv), fun u hu v hv => e.2.2.2 u hu v (h.2.1 v hv)⟩

/-- A record may drop an immediate win or use any subset of the safe prunings. -/
def Drop (E : β → β → Prop) (s : Side β) :=
  (∀ a, E (label s) a ∧ E a (label s)) ∨ ∃ y, Dominates E s y

theorem drop_spec {E : β → β → Prop} {s : Side β} (h : Drop E s) (t) :
    ¬loss E s t ∧ ¬loss E t s := by
  rcases h with h|⟨y,h⟩
  · constructor
    · intro e
      rw [loss] at e
      exact e.1 (h (label t)).1
    · intro e
      rw [loss] at e
      exact e.1 (h (label t)).2
  · exact ⟨prune_left h t,prune_right h t⟩

noncomputable section
open Classical
variable (f : α → β) (E : β → β → Prop) (choose : Side β → Prop)

def record : Side α → Option (Side β)
  | .node a c =>
    let u := Side.node (f a) (c.filterMap (record))
    if choose u ∧ Drop E u then none else some u

def raw (s : Side α) : Side β :=
  .node (f (label s)) ((sons s).filterMap (record f E choose))

theorem rec_eq (s : Side α) : record f E choose s =
    if choose (raw f E choose s) ∧ Drop E (raw f E choose s) then none
    else some (raw f E choose s) := by
  cases s
  rw [record]
  rfl

theorem raw_left (s : Side α) (v : Option (Side β)) :
    test E (record f E choose s) v ↔ test E (some (raw f E choose s)) v := by
  rw [rec_eq]
  split
  · rename_i h
    cases v with
    | none => simp [test]
    | some t => exact iff_of_false id (drop_spec h.2 t).1
  · exact Iff.rfl

theorem raw_right (s : Side α) (u : Option (Side β)) :
    test E u (record f E choose s) ↔ test E u (some (raw f E choose s)) := by
  rw [rec_eq]
  split
  · rename_i h
    cases u with
    | none => simp [test]
    | some t => exact iff_of_false id (drop_spec h.2 t).2
  · exact Iff.rfl

theorem scan_left (xs : List (Side α)) (v : Option (Side β)) :
    (∀ u, u ∈ xs → ¬test E (record f E choose u) v) ↔
    ∀ y, y ∈ xs.filterMap (record f E choose) → ¬test E (some y) v := by
  constructor
  · intro h y hy
    obtain ⟨u,hu,e⟩ := List.mem_filterMap.mp hy
    rw [← e]
    exact h u hu
  · intro h u hu
    cases e : record f E choose u with
    | none => cases v <;> simp [test]
    | some y => exact h y (List.mem_filterMap.mpr ⟨u,hu,e⟩)

theorem scan_right (ys : List (Side α)) (u : Option (Side β)) :
    (∀ v, v ∈ ys → ¬test E u (record f E choose v)) ↔
    ∀ z, z ∈ ys.filterMap (record f E choose) → ¬test E u (some z) := by
  constructor
  · intro h z hz
    obtain ⟨v,hv,e⟩ := List.mem_filterMap.mp hz
    rw [← e]
    exact h v hv
  · intro h v hv
    cases e : record f E choose v with
    | none => cases u <;> simp [test]
    | some z => exact h z (List.mem_filterMap.mpr ⟨v,hv,e⟩)

theorem gluing (F : α → α → Prop) (corr : ∀ a b, F a b ↔ E (f a) (f b))
    (s t : Side α) :
    loss F s t ↔ test E (record f E choose s) (record f E choose t) := by
  rw [raw_left,raw_right]
  change loss F s t ↔ loss E (raw f E choose s) (raw f E choose t)
  rw [loss]
  conv => rhs; rw [loss]
  apply and_congr (not_congr (corr _ _))
  apply and_congr
  · refine Iff.trans ?_ (scan_left f E choose (sons s) (some (raw f E choose t)))
    refine forall_congr' fun u => imp_congr_right fun hu => not_congr ?_
    exact (gluing F corr u t).trans (raw_right f E choose t _)
  apply and_congr
  · refine Iff.trans ?_ (scan_right f E choose (sons t) (some (raw f E choose s)))
    refine forall_congr' fun v => imp_congr_right fun hv => not_congr ?_
    exact (gluing F corr s v).trans (raw_left f E choose s _)
  · constructor
    · intro h y hy z hz
      obtain ⟨u,hu,ey⟩ := List.mem_filterMap.mp hy
      obtain ⟨v,hv,ez⟩ := List.mem_filterMap.mp hz
      have k := (not_congr (gluing F corr u v)).mp (h u hu v hv)
      rw [ey,ez] at k
      exact k
    · intro h u hu v hv
      rw [gluing F corr u v]
      cases ey : record f E choose u <;> cases ez : record f E choose v
      · simp [test]
      · simp [test]
      · simp [test]
      · exact h _ (List.mem_filterMap.mpr ⟨u,hu,ey⟩) _ (List.mem_filterMap.mpr ⟨v,hv,ez⟩)
termination_by sizeOf s + sizeOf t
decreasing_by all_goals first | exact Nat.add_lt_add_right (smaller (by assumption)) _
                              | exact Nat.add_lt_add_left (smaller (by assumption)) _
                              | exact Nat.add_lt_add (smaller (by assumption)) (smaller (by assumption))

theorem substitute (F : α → α → Prop) (corr : ∀ a b, F a b ↔ E (f a) (f b))
    {s z : Side α} (eq : record f E choose s = record f E choose z) (t : Side α) :
    loss F s t ↔ loss F z t := by
  rw [gluing f E choose F corr,gluing f E choose F corr z,eq]
end
/-- The two child lists need only agree as sets, recursively. In particular
the certificate need not order or count duplicate local choices. -/
def Matches (R : α → α → Prop) (s z : Side α) : Prop :=
    R (label s) (label z) ∧
    (∀ u, u ∈ sons s → ∃ v, v ∈ sons z ∧ Matches R u v) ∧
    (∀ v, v ∈ sons z → ∃ u : {q // q ∈ sons s}, Matches R u.val v)
termination_by sizeOf s
decreasing_by all_goals first | exact smaller (by assumption) | exact smaller (Subtype.property _)

theorem transfer {R E : α → α → Prop}
    (sameTag : ∀ a b x y, R a b → R x y → (E a x ↔ E b y))
    {s t z w : Side α} (hs : Matches R s z) (ht : Matches R t w) :
    loss E s t ↔ loss E z w := by
  rw [loss]
  conv => rhs; rw [loss]
  have a := hs
  have b := ht
  rw [Matches] at a b
  obtain ⟨l,f,g⟩ := a
  obtain ⟨k,i,j⟩ := b
  ·
      constructor
      · intro h
        refine ⟨mt (sameTag _ _ _ _ l k).mpr h.1,?_,?_,?_⟩
        · intro v hv
          obtain ⟨⟨u,hu⟩,e⟩ := g v hv
          exact mt (transfer sameTag e ht).mpr (h.2.1 u hu)
        · intro y hy
          obtain ⟨⟨x,hx⟩,e⟩ := j y hy
          exact mt (transfer sameTag hs e).mpr (h.2.2.1 x hx)
        · intro v hv y hy
          obtain ⟨⟨u,hu⟩,e⟩ := g v hv
          obtain ⟨⟨x,hx⟩,d⟩ := j y hy
          exact mt (transfer sameTag e d).mpr (h.2.2.2 u hu x hx)
      · intro h
        refine ⟨mt (sameTag _ _ _ _ l k).mp h.1,?_,?_,?_⟩
        · intro u hu
          obtain ⟨v,hv,e⟩ := f u hu
          exact mt (transfer sameTag e ht).mp (h.2.1 v hv)
        · intro x hx
          obtain ⟨y,hy,e⟩ := i x hx
          exact mt (transfer sameTag hs e).mp (h.2.2.1 y hy)
        · intro u hu x hx
          obtain ⟨v,hv,e⟩ := f u hu
          obtain ⟨y,hy,d⟩ := i x hx
          exact mt (transfer sameTag e d).mp (h.2.2.2 v hv y hy)
termination_by sizeOf s + sizeOf t
decreasing_by all_goals first | exact Nat.add_lt_add_right (smaller (by assumption)) _
                              | exact Nat.add_lt_add_left (smaller (by assumption)) _
                              | exact Nat.add_lt_add (smaller (by assumption)) (smaller (by assumption))

/-- A black port. The second bit says some private choice, including
doing nothing, leaves a losing private game when the port is taken. -/
structure Black where
  bad : Prop
  take : Prop

def blackEnd (s t : Black) := s.bad ∨ t.bad ∨ (s.take ∧ t.take)
def zero : Side Black := .node ⟨False,False⟩ []
def one : Side Black := .node ⟨False,True⟩ []
def blackPrune (s : Side Black) := (label s).bad ∨
  zero ∈ sons s ∨ ((label s).take ∧ one ∈ sons s)

theorem black_safe (s : Side Black) (h : blackPrune s) : Drop blackEnd s := by
  rcases h with b|z|⟨p,o⟩
  · exact Or.inl (fun _ => ⟨Or.inl b,Or.inr (Or.inl b)⟩)
  · right
    refine ⟨zero,z,?_,?_,?_⟩ <;> simp [zero,sons,label,blackEnd] <;> grind
  · right
    refine ⟨one,o,?_,?_,?_⟩
    · simp [one,sons]
    · intro a e
      exact e.imp (fun k => False.elim k) (Or.imp id (And.imp (fun _ => p) id))
    · intro a e
      exact e.imp id (Or.imp (fun k => False.elim k) (And.imp id (fun _ => p)))

def deleted (s : Side Black) : Prop :=
  ¬(label s).bad ∧ ∀ y, y ∈ sons s → ¬ deleted y
termination_by sizeOf s
decreasing_by exact smaller (by assumption)

theorem zero_left (t : Side Black) : loss blackEnd zero t ↔ deleted t := by
  rw [loss,deleted]
  simp only [blackEnd,zero,label,sons,false_or,false_and,or_false,List.not_mem_nil,
    false_implies,implies_true,true_and,and_true]
  exact and_congr Iff.rfl (forall_congr' fun u => imp_congr_right fun hu =>
    not_congr (zero_left u))
termination_by sizeOf t
decreasing_by exact smaller (by assumption)

noncomputable def black := record id blackEnd blackPrune

theorem gluing_black (s t) :
    loss blackEnd s t ↔ test blackEnd (black s) (black t) :=
  gluing id blackEnd blackPrune blackEnd (fun _ _ => Iff.rfl) s t

theorem delete_zero {s : Side Black} (h : black s = some zero) (t : Side Black) :
    loss blackEnd s t ↔ deleted t := by
  have k : black zero = some zero := by
    unfold black
    rw [rec_eq]
    simp [blackPrune,raw,zero,label,sons]
  rw [← zero_left, gluing_black,gluing_black zero,h,k]

/-- G stores all choices with the port forced black. H stores those
that actually expose it. C is the child list of the enclosing node. -/
structure White where
  bad : Prop
  G : List (Side Black)
  H : List (Side Black)

def hit (l r : List (Side Black)) := ∃ u ∈ l, ∃ v ∈ r, loss blackEnd u v
def whiteEnd (s t : White) :=
  s.bad ∨ t.bad ∨ hit s.H t.G ∨ hit s.G t.H
noncomputable def force (s : White) : White :=
  ⟨s.bad,s.G.filterMap black,s.H.filterMap black⟩

theorem forced (l r : List (Side Black)) :
    hit l r ↔ hit (l.filterMap black) (r.filterMap black) := by
  constructor
  · rintro ⟨u,hu,v,hv,e⟩
    rw [gluing_black] at e
    cases x : black u <;> cases y : black v <;> rw [x,y] at e <;> try contradiction
    exact ⟨_,List.mem_filterMap.mpr ⟨u,hu,x⟩,_,List.mem_filterMap.mpr ⟨v,hv,y⟩,e⟩
  · rintro ⟨u,hu,v,hv,e⟩
    obtain ⟨s,hs,x⟩ := List.mem_filterMap.mp hu
    obtain ⟨t,ht,y⟩ := List.mem_filterMap.mp hv
    refine ⟨s,hs,t,ht,?_⟩
    rw [gluing_black,x,y]
    exact e

theorem gluing_white (prune : Side White → Prop) (s t) :
    loss whiteEnd s t ↔
    test whiteEnd (record force whiteEnd prune s) (record force whiteEnd prune t) := by
  apply gluing
  intro a b
  exact or_congr Iff.rfl (or_congr Iff.rfl (or_congr (forced _ _) (forced _ _)))

theorem hit_mono {l r u v : List (Side Black)}
    (hl : l ⊆ u) (hr : r ⊆ v) (h : hit l r) : hit u v := by
  obtain ⟨x,hx,y,hy,p⟩ := h
  exact ⟨x,hl hx,y,hr hy,p⟩

theorem white_safe {s y : Side White} (hy : y ∈ sons s)
    (c : sons y ⊆ sons s) (alive : ¬(label y).bad)
    (g : (label y).G ⊆ (label s).G) (h : (label y).H ⊆ (label s).H) :
    Drop whiteEnd s := by
  refine Or.inr ⟨y,hy,fun _ h => c h,?_,?_⟩
  · intro a p
    exact p.imp (fun b => (alive b).elim)
      (Or.imp id (Or.imp (hit_mono h (fun _ i => i)) (hit_mono g (fun _ i => i))))
  · intro a p
    exact p.imp id (Or.imp (fun b => (alive b).elim)
      (Or.imp (hit_mono (fun _ i => i) g) (hit_mono (fun _ i => i) h)))

#print axioms gluing
#print axioms transfer
#print axioms substitute
#print axioms prune_left
#print axioms prune_right
#print axioms black_safe
#print axioms gluing_black
#print axioms gluing_white
#print axioms delete_zero
#print axioms white_safe

end LinkStones.Port
