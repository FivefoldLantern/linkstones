import LinkStones.Geometry.Reflect

namespace LinkStones.Geometry

variable {m n : Nat} {p q : Cell} {x : State}

theorem first_adj (hx : Move m n (fun b => b = p) x) (hq : x q) (ne : q ≠ p) :
    Adj p q := by
  obtain ⟨_,_,b,rfl,h⟩ := hx.2.2 _ hq ne
  exact h

theorem cover_opening (i : Inside m n p) (v d v' d' : Bool) (k l : Nat)
    (one : Distance d n p.2 = Distance v m p.1 + k * (m+1))
    (two : Distance d' n p.2 = Distance v' m p.1 + l * (m+1))
    (all : ∀ q, Inside m n q → Adj p q → Forward v d p q ∨ Forward v' d' p q) :
    Opening m n p := by
  refine ⟨i, Losing.intro ?_⟩
  intro x hx
  obtain ⟨q,hq,ne⟩ := hx.2.1
  rcases all q (hx.2.2 _ hq ne).1 (first_adj hx hq ne) with h|h
  · exact reflected (start i v d) k one x hx q hq h
  · exact reflected (start i v' d') l two x hx q hq h

theorem square_main {r : Nat} (hr : 1 ≤ r) (hm : r ≤ m) :
    Opening m m (r,r) := by
  apply cover_opening (by simp [Inside]; omega) false false true true 0 0 <;>
    simp [Distance, Forward, Ahead, Adj] <;> intros <;> omega

theorem square_other {r : Nat} (hr : 1 ≤ r) (hm : r ≤ m) :
    Opening m m (r,m+1-r) := by
  apply cover_opening (by simp [Inside]; omega) false true true false 0 0 <;>
    simp [Distance, Forward, Ahead, Adj] <;> intros <;> omega

theorem square (i : Inside m m p) (h : p.1 = p.2 ∨ p.1 + p.2 = m+1) :
    Opening m m p := by
  rcases p with ⟨r,c⟩
  simp only [Inside] at i
  rcases h with h|h
  · have e : c = r := by omega
    exact e.symm ▸ square_main i.1 i.2.1
  · have e : c = m+1-r := by omega
    rw [e]
    exact square_other i.1 i.2.1

theorem family_A {r j t : Nat} (hr : 1 ≤ r) (hm : r ≤ m) (hj : j < t) :
    Opening m (t*(m+1)-1) (r,j*(m+1)+r) := by
  have e : t*(m+1) = j*(m+1)+(t-j-1)*(m+1)+(m+1) := by
    have h : t = j+(t-j-1)+1 := by omega
    calc
      t*(m+1) = (j+(t-j-1)+1)*(m+1) := congrArg (· * (m+1)) h
      _ = _ := by rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]
  apply cover_opening (by simp [Inside]; omega) false false true true j (t-j-1) <;>
    simp [Distance, Forward, Ahead, Adj] <;> intros <;> omega

theorem family_B (hm : 3 ≤ m) (hn : m ≤ n) (res : n % (m+1) = m-2) :
    Opening m n (1,m) := by
  have eq := Nat.mod_add_div n (m+1)
  rw [res, Nat.mul_comm] at eq
  have pos : 0 < n/(m+1) := by
    by_cases h : n/(m+1) = 0
    · rw [h, Nat.zero_mul] at eq
      omega
    exact Nat.pos_of_ne_zero h
  have split : n/(m+1)*(m+1) = (n/(m+1)-1)*(m+1)+(m+1) := by
    rw [← Nat.succ_mul, show (n/(m+1)-1).succ = n/(m+1) by omega]
  apply cover_opening (by simp [Inside]; omega) true false true true 0 (n/(m+1)-1) <;>
    simp [Distance, Forward, Ahead, Adj, Inside] <;> intros <;> omega

theorem family_C {h : Nat} (hm : 3 ≤ m) (hn : m ≤ n) (odd : m = 2*h-1)
    (res : n % (m+1) = h) : Opening m n (h,1) := by
  have eq := Nat.mod_add_div n (m+1)
  rw [res, Nat.mul_comm] at eq
  apply cover_opening (by simp [Inside]; omega) false true true true (n/(m+1)) (n/(m+1)) <;>
    simp [Distance, Forward, Ahead, Adj, Inside] <;> intros <;> omega



/-- A forced vertical reset when neither north nor east was used. -/
theorem family_D {h : Nat} (hm : 3 ≤ m) (hn : m ≤ n) (odd : m = 2*h-1)
    (res : n % (m+1) = h-1) : Opening m n (h-1,1) := by
  have eq := Nat.mod_add_div n (m+1)
  rw [res, Nat.mul_comm] at eq
  have i : Inside m n (h-1,1) := by simp [Inside]; omega
  refine ⟨i,Losing.intro ?_⟩
  intro x mx
  by_cases hit : ∃ q, x q ∧ Forward false true (h-1,1) q
  · obtain ⟨q,hq,hf⟩ := hit
    exact reflected (start i false true) (n/(m+1)) (by simp [Distance]; omega) x mx q hq hf
  have valid := mx.valid (start i false true).valid
  have limited : ∀ q, x q → q = (h-1,1) ∨ q = (h,1) := by
    intro q hq
    by_cases e : q = (h-1,1)
    · exact .inl e
    have adj := first_adj mx hq e
    have hi := valid _ hq
    have nf : ¬Forward false true (h-1,1) q := fun f => hit ⟨q,hq,f⟩
    right
    apply Prod.ext <;> simp [Forward,Ahead,Inside,Adj] at adj hi nf ⊢ <;> omega
  have stone : x (h,1) := by
    obtain ⟨q,hq,ne⟩ := mx.2.1
    rwa [← (limited q hq).resolve_left ne]
  have hp : Playable m n x (h+1,1) := by
    refine ⟨by simp [Inside]; omega, ?_, _,stone,by simp [Adj]⟩
    intro hx
    have hl := limited _ hx
    simp at hl
    omega
  apply virtual hp
  have lead : Leader m n (Put x (h+1,1)) true true (h+1,1) := by
    refine ⟨(place hp).valid valid,.inr rfl,?_⟩
    rintro b (hb|rfl)
    · rcases limited b hb with rfl|rfl <;> simp [Behind,Before] <;> omega
    simp [Behind,Before]
  intro z mz q hq f
  apply reflected lead (n/(m+1)) (by simp [Distance]; omega) z mz q hq
  obtain ⟨hi,adj,nn⟩ := f
  have no : ¬Adj (h-1,1) q := fun ad => nn ⟨_,mx.1 _ rfl,ad⟩
  simp [Inside,Adj,Forward,Ahead] at hi adj no ⊢
  omega

/-- Both right-going paths start afresh after a horizontal reset. -/
theorem family_E {h : Nat} (hm : 3 ≤ m) (hn : m ≤ n) (odd : m = 2*h-1)
    (res : n % (m+1) = 1) : Opening m n (h,h) := by
  have eq := Nat.mod_add_div n (m+1)
  rw [res, Nat.mul_comm] at eq
  have pos : 0 < n/(m+1) := by
    apply Nat.pos_of_ne_zero
    intro he
    rw [he,Nat.zero_mul] at eq
    omega
  have split : n/(m+1)*(m+1) = (n/(m+1)-1)*(m+1)+(m+1) := by
    rw [← Nat.succ_mul, show (n/(m+1)-1).succ = n/(m+1) by omega]
  have i : Inside m n (h,h) := by simp [Inside]; omega
  refine ⟨i,Losing.intro ?_⟩
  intro x mx
  by_cases hit : ∃ q, x q ∧ (Forward false false (h,h) q ∨ Forward true false (h,h) q)
  · obtain ⟨q,hq,hf|hf⟩ := hit
    · exact reflected (start i false false) 0 (by simp [Distance]) x mx q hq hf
    · exact reflected (start i true false) 0 (by simp [Distance]; omega) x mx q hq hf
  have valid := mx.valid (start i false true).valid
  have limited : ∀ q, x q → q = (h,h) ∨ q = (h,h+1) := by
    intro q hq
    by_cases e : q = (h,h)
    · exact .inl e
    have adj := first_adj mx hq e
    have nf : ¬(Forward false false (h,h) q ∨ Forward true false (h,h) q) :=
      fun f => hit ⟨q,hq,f⟩
    right
    apply Prod.ext <;> simp [Forward,Ahead,Adj] at adj nf ⊢ <;> omega
  have stone : x (h,h+1) := by
    obtain ⟨q,hq,ne⟩ := mx.2.1
    rwa [← (limited q hq).resolve_left ne]
  have hp : Playable m n x (h,h+2) := by
    refine ⟨by simp [Inside]; omega, ?_, _,stone,by simp [Adj]⟩
    intro hx
    have hl := limited _ hx
    simp at hl
  apply virtual hp
  have lead (v : Bool) : Leader m n (Put x (h,h+2)) v true (h,h+2) := by
    refine ⟨(place hp).valid valid,.inr rfl,?_⟩
    rintro b (hb|rfl)
    · rcases limited b hb with rfl|rfl <;> simp [Behind,Before] <;> omega
    simp [Behind,Before]
  intro z mz q hq f
  have hf : Forward false true (h,h+2) q ∨ Forward true true (h,h+2) q := by
    obtain ⟨_,adj,nn⟩ := f
    have no : ¬Adj (h,h) q := fun ad => nn ⟨_,mx.1 _ rfl,ad⟩
    simp [Adj,Forward,Ahead] at adj no ⊢
    omega
  rcases hf with hf|hf
  · exact reflected (lead false) (n/(m+1)-1) (by simp [Distance]; omega) z mz q hq hf
  · exact reflected (lead true) (n/(m+1)-1) (by simp [Distance]; omega) z mz q hq hf

end LinkStones.Geometry
