import LinkStones.Geometry.Openings

/-! The branch where the second attack contains both (1,3) and (2,2).
The exceptional advance along the top row can be cut off immediately
when (1,5) is played. If it is not played, the ordinary leading-column
bound is restored by the skip to (5,6). -/
namespace LinkStones.Geometry
variable {n : Nat} {a x : State}

theorem fresh_excludes {p q b : Cell} (f : Fresh 5 n x p q)
    (hb : x b) : ¬Adj b q := fun ad => f.2.2 ⟨_,hb,ad⟩

theorem put_leader {p : Cell} (hp : Playable 5 n x p) (valid : Valid 5 n x)
    (bound : ∀ b, x b → b.2 < p.2) (v : Bool) :
    Leader 5 n (Put x p) v true p := by
  refine ⟨(place hp).valid valid,.inr rfl,?_⟩
  rintro b (hb|rfl)
  · have l := bound b hb
    simp [Behind,Before]; omega
  · simp [Behind,Before]

theorem right_reset {r c : Nat} (old : x (r,c)) {q : Cell}
    (f : Fresh 5 n x (r,c+2) q) (edge : r = 1 ∨ r = 5) :
    Forward (r == 1) true (r,c+2) q := by
  have no := fresh_excludes f old
  obtain ⟨i,ad,_⟩ := f
  rcases edge with rfl|rfl <;> simp [Forward,Ahead,Inside,Adj] at no i ad ⊢ <;> omega

theorem advance_bound {c : Nat} (mx : Move 5 n a x)
    (b : ∀ q, a q → q.2 ≤ c ∧ (q.2 = c → q.1 = 1)) :
    ∀ q, x q → q.2 ≤ c+1 ∧ (q.2 = c+1 → q.1 = 1) := by
  intro q hq
  rcases mx.reach hq with h|⟨p,hp,ad⟩
  · have := b q h; omega
  · have := b p hp; unfold Adj at ad; omega

theorem branch_skip {k : Nat} (width : n = 10+6*k)
    (v : Valid 5 n a) (old : a (5,4)) (b : ∀ q, a q → q.2 ≤ 4) :
    Hit 5 n a (Forward true true (5,4)) := by
  have lead : Leader 5 n a true true (5,4) := by
    refine ⟨v,old,?_⟩
    intro q hq
    exact ⟨b q hq,fun _ => (v q hq).2.1⟩
  apply skip_step lead rfl (by simp [Distance]; omega)
  intro y hy _
  exact reflected hy k (by simp [Distance,Skip,Advance]; omega)

theorem branch_second {k : Nat} (width : n = 10+6*k)
    (v : Valid 5 n a) (old : a (4,3))
    (rows : ∀ p, a p → p.1 ≤ 4)
    (b : ∀ q, a q → q.2 ≤ 4 ∧ (q.2 = 4 → q.1 = 1)) :
    Hit 5 n a (Forward true true (4,3)) := by
  intro x mx q hq f
  have valid := mx.valid v
  have top := advance_bound mx b
  by_cases top5 : x (1,5)
  · have hp : Playable 5 n x (1,6) := by
      refine ⟨by simp [Inside]; omega,fun h => ?_,_,top5, by simp [Adj]⟩
      have := top _ h
      simp at this
    apply virtual hp
    have lead := put_leader hp valid (fun q hq => Nat.lt_succ_of_le (top q hq).1) true
    intro y my z hz fresh
    apply reflected lead k (by simp [Distance]; omega) y my z hz
    have top4 : a (1,4) := by
      rcases mx.reach top5 with ha|⟨p,hp,ad⟩
      · have := b _ ha; simp at this
      have bp := b _ hp
      have e : p = (1,4) := by apply Prod.ext <;> simp [Adj] at ad ⊢ <;> omega
      exact e ▸ hp
    have no := fresh_excludes fresh (mx.1 _ top4)
    obtain ⟨i,ad,_⟩ := fresh
    simp [Inside,Adj,Forward,Ahead] at i ad no ⊢
    omega
  have bound : ∀ p, x p → p.2 ≤ 4 := by
    intro p hp
    have l := top p hp
    by_cases e : p.2 = 5
    · have eq : p = (1,5) := Prod.ext (l.2 e) e
      exact (top5 (eq ▸ hp)).elim
    omega
  have hp : Playable 5 n x (5,4) := by
    refine ⟨by simp [Inside]; omega, ?_, q,hq, ?_⟩
    · intro hx
      rcases mx.reach hx with ha|⟨p,hp,ad⟩
      · have := b _ ha; simp at this
      have bp := b _ hp
      simp [Adj] at ad
      have := rows _ hp
      omega
    · simp [Adj,Forward,Ahead] at f ⊢; omega
  apply virtual hp
  have lim : ∀ p, Put x (5,4) p → p.2 ≤ 4 := by
    rintro p (h|rfl)
    · exact bound _ h
    · decide
  intro y my z hz fresh
  apply branch_skip width ((place hp).valid valid) (.inr rfl) lim y my z hz
  have no := fresh_excludes fresh (mx.1 _ old)
  obtain ⟨_,ad,_⟩ := fresh
  simp [Adj,Forward,Ahead] at ad no ⊢
  omega



theorem branch_first {k : Nat} (width : n = 10+6*k)
    (v : Valid 5 n a) (old : a (3,2))
    (rows : ∀ p, a p → p.1 ≤ 3)
    (b : ∀ q, a q → q.2 ≤ 3 ∧ (q.2 = 3 → q.1 = 1)) :
    Hit 5 n a (Forward true true (3,2)) := by
  intro x mx q hq f
  have valid := mx.valid v
  have top := advance_bound mx b
  have hp : Playable 5 n x (4,3) := by
    refine ⟨by simp [Inside]; omega, ?_, q,hq, ?_⟩
    · intro hx
      rcases mx.reach hx with ha|⟨p,hp,ad⟩
      · have := rows _ ha; simp at this
      have bp := b _ hp
      have := rows _ hp
      simp [Adj] at ad
      omega
    · simp [Adj,Forward,Ahead] at f ⊢; omega
  apply virtual hp
  have lim : ∀ p, Put x (4,3) p → p.2 ≤ 4 ∧ (p.2 = 4 → p.1 = 1) := by
    rintro p (h|rfl)
    · exact top _ h
    · decide
  have rows' : ∀ p, Put x (4,3) p → p.1 ≤ 4 := by
    rintro p (h|rfl)
    · rcases mx.reach h with ha|⟨z,hz,ad⟩
      · have := rows _ ha; omega
      have := rows _ hz
      unfold Adj at ad; omega
    · decide
  intro y my z hz fresh
  apply branch_second width ((place hp).valid valid) (.inr rfl) rows' lim y my z hz
  have no := fresh_excludes fresh (mx.1 _ old)
  obtain ⟨_,ad,_⟩ := fresh
  simp [Adj,Forward,Ahead] at ad no ⊢
  omega

end LinkStones.Geometry
