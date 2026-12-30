import LinkStones.Geometry.ToTail
import LinkStones.Geometry.Exceptional
import LinkStones.Geometry.Mirror

namespace LinkStones.Geometry
variable {n : Nat} {a x : State}

/-- Common set after the two different openings and their forced resets. -/
def Triangle (q : Cell) : Prop := q = (1,1) ∨ q = (1,2) ∨ q = (2,1)

theorem second_bound (mx : Move 5 n Triangle x) :
    ∀ p, x p → p.1 ≤ 3 ∧ p.2 ≤ 3 ∧ (p.2 = 3 → p.1 = 1) ∧
      (p.2 = 2 → p.1 ≤ 2) ∧ (p.1 = 3 → p.2 = 1) := by
  intro p hp
  rcases mx.reach hp with (rfl|rfl|rfl)|⟨q,(rfl|rfl|rfl),ad⟩ <;>
    first | decide | (simp [Adj] at ad; omega)

theorem triangle_valid (hn : 3 ≤ n) : Valid 5 n Triangle := by
  rintro p (rfl|rfl|rfl) <;> simp [Inside] <;> omega

theorem five_zero_second (tail : Tail) {k : Nat} (width : n = 12+6*k)
    (mx : Move 5 n Triangle x) (h31 : x (3,1)) : Winning 5 n x := by
  have v : Valid 5 n Triangle := triangle_valid (by omega)
  have valid := mx.valid v
  have lead : Leader 5 n Triangle true true (1,2) := by
    refine ⟨v,.inr (.inl rfl),?_⟩
    rintro p (rfl|rfl|rfl) <;> simp [Behind,Before]
  by_cases hit : ∃ q, x q ∧ Forward true true (1,2) q
  · obtain ⟨q,hq,hf⟩ := hit
    exact reflected lead (k+1) (by simp [Distance]; omega) x mx q hq hf
  have bound : ∀ p, x p → p.2 ≤ 2 := by
    intro p hp
    have b := second_bound mx p hp
    have no : ¬Forward true true (1,2) p := fun hf => hit ⟨p,hp,hf⟩
    simp [Forward,Ahead] at no
    omega
  have hp : Playable 5 n x (3,2) := by
    refine ⟨by simp [Inside]; omega,fun h => ?_,_,h31, by simp [Adj]⟩
    have := second_bound mx _ h; simp at this
  apply virtual hp
  have lead' : Leader 5 n (Put x (3,2)) true true (3,2) := by
    refine ⟨(place hp).valid valid,.inr rfl,?_⟩
    rintro p (h|rfl)
    · exact ⟨bound _ h,fun _ => (second_bound mx _ h).1⟩
    · simp [Behind,Before]
  intro y my q hq f
  apply to_tail tail lead' k (by simp [Distance]; omega) y my q hq
  have no := fresh_excludes f (mx.1 (2,1) (.inr (.inr rfl)))
  obtain ⟨_,ad,_⟩ := f
  simp [Adj,Forward,Ahead] at ad no ⊢
  omega

theorem five_four_second (tail : Tail) {k : Nat} (width : n = 10+6*k)
    (mx : Move 5 n Triangle x) (h13 : x (1,3)) : Winning 5 n x := by
  have valid := mx.valid (triangle_valid (by omega))
  by_cases h22 : x (2,2)
  · have hp : Playable 5 n x (3,2) := by
      refine ⟨by simp [Inside]; omega,fun h => ?_,_,h22, by simp [Adj]⟩
      have := second_bound mx _ h; simp at this
    apply virtual hp
    have rows : ∀ p, Put x (3,2) p → p.1 ≤ 3 := by
      rintro p (h|rfl)
      · exact (second_bound mx _ h).1
      · decide
    have bound : ∀ p, Put x (3,2) p → p.2 ≤ 3 ∧ (p.2 = 3 → p.1 = 1) := by
      rintro p (h|rfl)
      · have := second_bound mx _ h; omega
      · decide
    intro y my q hq f
    apply branch_first width ((place hp).valid valid) (.inr rfl) rows bound y my q hq
    have no := fresh_excludes f (mx.1 (2,1) (.inr (.inr rfl)))
    obtain ⟨_,ad,_⟩ := f
    simp [Adj,Forward,Ahead] at ad no ⊢
    omega
  by_cases h31 : x (3,1)
  · have hp : Playable 5 n x (2,2) :=
      ⟨by simp [Inside]; omega,h22,_,mx.1 (2,1) (.inr (.inr rfl)), by simp [Adj]⟩
    apply virtual hp
    intro y my q hq f
    have no1 := fresh_excludes f h31
    have no2 := fresh_excludes f h13
    have no3 := fresh_excludes f (mx.1 (1,1) (.inl rfl))
    obtain ⟨_,ad,_⟩ := f
    simp [Adj] at ad no1 no2 no3
    omega
  have bound : ∀ p, x p → p.2 < 4 := by
    intro p hp
    exact Nat.lt_succ_of_le (second_bound mx _ hp).2.1
  have hp : Playable 5 n x (1,4) := by
    refine ⟨by simp [Inside]; omega,fun h => ?_,_,h13, by simp [Adj]⟩
    have := bound _ h; simp at this
  apply virtual hp
  have lead := put_leader hp valid bound true
  intro y my q hq f
  have hf : Forward true true (1,4) q :=
    right_reset (mx.1 (1,2) (.inr (.inl rfl))) f (.inl rfl)
  cases k with
  | zero =>
    apply at_tail tail lead rfl (by simp; omega) _ y my q hq hf
    rintro p (h|rfl) ne
    · exact Nat.ne_of_lt (bound _ h)
    · exact (ne rfl).elim
  | succ k =>
    exact to_tail tail lead k (by simp [Distance]; omega) y my q hq hf


theorem five_zero (tail : Tail) {k : Nat} (width : n = 12+6*k) :
    Opening 5 n (1,2) := by
  have i : Inside 5 n (1,2) := by simp [Inside]; omega
  refine ⟨i,Losing.intro ?_⟩
  intro x mx
  by_cases hit : ∃ q, x q ∧ Forward true true (1,2) q
  · obtain ⟨q,hq,hf⟩ := hit
    exact reflected (start i true true) (k+1) (by simp [Distance]; omega) x mx q hq hf
  have valid := mx.valid (start i true true).valid
  have limited : ∀ q, x q → q = (1,2) ∨ q = (1,1) := by
    intro q hq
    by_cases e : q = (1,2)
    · exact .inl e
    have adj := first_adj mx hq e
    have hi := valid _ hq
    have nf : ¬Forward true true (1,2) q := fun f => hit ⟨q,hq,f⟩
    right
    apply Prod.ext <;> simp [Forward,Ahead,Inside,Adj] at adj hi nf ⊢ <;> omega
  have h11 : x (1,1) := by
    obtain ⟨q,hq,ne⟩ := mx.2.1
    rwa [← (limited q hq).resolve_left ne]
  have hp : Playable 5 n x (2,1) := by
    refine ⟨by simp [Inside]; omega, fun h => ?_,_,h11, by simp [Adj]⟩
    have := limited _ h
    simp at this
  have eq : Put x (2,1) = Triangle := by
    funext q
    apply propext
    constructor
    · rintro (h|rfl)
      · rcases limited _ h with rfl|rfl <;> simp [Triangle]
      · simp [Triangle]
    · rintro (rfl|rfl|rfl)
      · exact .inl h11
      · exact .inl (mx.1 _ rfl)
      · exact .inr rfl
  apply virtual hp
  rw [eq]
  intro y my q hq f
  have no := fresh_excludes f (mx.1 _ rfl)
  obtain ⟨hi,ad,_⟩ := f
  have e : q = (3,1) := by
    apply Prod.ext <;> simp [Inside,Adj] at hi ad no ⊢ <;> omega
  exact five_zero_second tail width my (e ▸ hq)

theorem five_four (tail : Tail) {k : Nat} (width : n = 10+6*k) :
    Opening 5 n (2,1) := by
  have i : Inside 5 n (2,1) := by simp [Inside]; omega
  refine ⟨i,Losing.intro ?_⟩
  intro x mx
  by_cases hit : ∃ q, x q ∧ Forward true true (2,1) q
  · obtain ⟨q,hq,hf⟩ := hit
    exact reflected (start i true true) (k+1) (by simp [Distance]; omega) x mx q hq hf
  have valid := mx.valid (start i true true).valid
  have limited : ∀ q, x q → q = (2,1) ∨ q = (1,1) := by
    intro q hq
    by_cases e : q = (2,1)
    · exact .inl e
    have adj := first_adj mx hq e
    have hi := valid _ hq
    have nf : ¬Forward true true (2,1) q := fun f => hit ⟨q,hq,f⟩
    right
    apply Prod.ext <;> simp [Forward,Ahead,Inside,Adj] at adj hi nf ⊢ <;> omega
  have h11 : x (1,1) := by
    obtain ⟨q,hq,ne⟩ := mx.2.1
    rwa [← (limited q hq).resolve_left ne]
  have hp : Playable 5 n x (1,2) := by
    refine ⟨by simp [Inside]; omega, fun h => ?_,_,h11, by simp [Adj]⟩
    have := limited _ h
    simp at this
  have eq : Put x (1,2) = Triangle := by
    funext q
    apply propext
    constructor
    · rintro (h|rfl)
      · rcases limited _ h with rfl|rfl <;> simp [Triangle]
      · simp [Triangle]
    · rintro (rfl|rfl|rfl)
      · exact .inl h11
      · exact .inr rfl
      · exact .inl (mx.1 _ rfl)
  apply virtual hp
  rw [eq]
  intro y my q hq f
  have no := fresh_excludes f (mx.1 _ rfl)
  obtain ⟨hi,ad,_⟩ := f
  have e : q = (1,3) := by
    apply Prod.ext <;> simp [Inside,Adj] at hi ad no ⊢ <;> omega
  exact five_four_second tail width my (e ▸ hq)


/-- The four short widths and the single exceptional width are separate
finite statements. No computation is assumed for unbounded widths. -/
structure ShortCases : Prop where
  one : Opening 5 1 (1,1)
  two : Opening 5 2 (1,1)
  three : Opening 5 3 (1,1)
  four : Opening 5 4 (2,1)
  six : Opening 5 6 (1,2)

theorem five (bottom : BottomTail) (short : ShortCases) (n : Nat) (hn : 0 < n) :
    ∃ p, Opening 5 n p := by
  have tail := tail_of_bottom bottom
  have small : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 6 ∨ (5 ≤ n ∧ n ≠ 6) := by omega
  rcases small with rfl|rfl|rfl|rfl|rfl|⟨large,ne⟩
  · exact ⟨_,short.one⟩
  · exact ⟨_,short.two⟩
  · exact ⟨_,short.three⟩
  · exact ⟨_,short.four⟩
  · exact ⟨_,short.six⟩
  have residues : n%6=0 ∨ n%6=1 ∨ n%6=2 ∨ n%6=3 ∨ n%6=4 ∨ n%6=5 := by omega
  rcases residues with r|r|r|r|r|r
  · exact ⟨_,five_zero tail (k := n/6-2) (by omega)⟩
  · exact ⟨_,family_E (h := 3) (by decide) large rfl r⟩
  · exact ⟨_,family_D (h := 3) (by decide) large rfl r⟩
  · exact ⟨_,family_C (h := 3) (by decide) large rfl r⟩
  · exact ⟨_,five_four tail (k := n/6-1) (by omega)⟩
  · have e : n = (n/6+1)*(5+1)-1 := by omega
    exact ⟨(1,1),e.symm ▸ family_A (r := 1) (m := 5) (j := 0) (t := n/6+1)
      (by decide) (by decide) (by omega)⟩

end LinkStones.Geometry
