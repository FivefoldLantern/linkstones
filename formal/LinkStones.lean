import LinkStones.Four.Results
import LinkStones.Four.Three
import LinkStones.Short.Atlas
import LinkStones.Geometry.Narrow
import LinkStones.Geometry.Tree
import LinkStones.Seven.Result
import LinkStones.Eight.Corner

/-! Main results, stated in the original occupied-set game. -/
namespace LinkStones
open Geometry

theorem four_rows (n : Nat) (hn : 0 < n) :
    (∃ p, Opening 4 n p) ↔ 3 ≤ n := Four.winner n hn

theorem four_opening (n : Nat) (hn : 3 ≤ n) : Opening 4 n (Four.cell n) :=
  Four.table n hn

theorem three_rows (n : Nat) (hn : 3 ≤ n) : ∃ p, Opening 3 n p := by
  have h : n%2 = 0 ∨ n%4 = 1 ∨ n%4 = 3 := by omega
  rcases h with r|r|r
  · exact ⟨_,Four.Three.even n (by omega) r⟩
  · exact ⟨_,family_B (m:=3) (by decide) hn r⟩
  · have e : n = (n/4+1)*(3+1)-1 := by omega
    exact ⟨(1,1),e.symm ▸ family_A (r:=1) (m:=3) (t:=n/4+1) (j:=0)
      (by decide) (by decide) (by omega)⟩

/-- Classification from the first paper, including the three shorter heights. -/
theorem narrow (m n : Nat) (lo : 1 ≤ m) (hi : m ≤ 4) (hn : m ≤ n) :
    (∀ p, Inside m n p → Winning m n (fun q => q = p)) ↔
      (m = 1 ∧ n%2 = 0) ∨ (m = 2 ∧ n%3 = 1) := by
  have e : (∀ p, Inside m n p → Winning m n (fun q => q = p)) ↔
      ¬(∃ p, Opening m n p) := by
    constructor
    · rintro h ⟨p, hp⟩
      exact hp.2.exclusive (h p hp.1)
    intro h p hp
    exact (outcome ..).resolve_left fun l => h ⟨p,hp,l⟩
  rw [e]
  have h : m=1 ∨ m=2 ∨ m=3 ∨ m=4 := by omega
  rcases h with rfl|rfl|rfl|rfl
  · rw [one_row n (by omega)]
    omega
  · rw [two_rows n (by omega)]
    omega
  · simp [three_rows n hn]
  · rw [four_rows n (by omega)]
    omega

theorem squares {n : Nat} {p : Cell} (inside : Inside n n p)
    (diag : p.1 = p.2 ∨ p.1 + p.2 = n+1) : Opening n n p :=
  square inside diag

theorem shortFive : ShortCases :=
  ⟨Seven.one, Seven.two, Seven.three, Seven.four, Seven.six⟩

theorem five_rows (n : Nat) (hn : 0 < n) : ∃ p, Opening 5 n p :=
  five Seven.bottomTail shortFive n hn

theorem five_opening (n : Nat) (hn : 5 ≤ n) : Opening 5 n (fiveCell n) :=
  five_table Seven.bottomTail shortFive n hn

/-- The recursive notion of loss agrees with ordinary normal play. -/
theorem losing_iff {m n : Nat} {a : State} :
    Losing m n a ↔ ∀ x, Move m n a x → ¬Losing m n x := by
  constructor
  · exact fun l x move bad => bad.exclusive (l.respond move)
  · exact fun h => Losing.intro fun x move => (outcome ..).resolve_left (h _ move)

private theorem connected {m n : Nat} {a : State}
    (closed : ∀ p q, a p → Inside m n q → Adj p q → a q)
    (p q : Cell) (ip : Inside m n p) (iq : Inside m n q) (hp : a p) : a q := by
  let d (b : Cell) := (p.1-b.1)+(b.1-p.1)+(p.2-b.2)+(b.2-p.2)
  suffices aux : ∀ r, ∀ b, Inside m n b → d b ≤ r → a b from aux (d q) _ iq (Nat.le_refl _)
  intro r
  induction r with
  | zero =>
    intro b _ he
    have : b = p := by apply Prod.ext <;> unfold d at he <;> omega
    rwa [this]
  | succ r ih =>
    intro b ib he
    by_cases eq : b = p
    · rwa [eq]
    have next : ∃ t, Inside m n t ∧ Adj t b ∧ d t ≤ r := by
      simp only [Inside,Prod.ext_iff,d] at ip ib eq he
      by_cases h : b.1 < p.1
      · exact ⟨(b.1+1,b.2),by simp [Inside,Adj,d]; omega⟩
      by_cases h' : p.1 < b.1
      · exact ⟨(b.1-1,b.2),by simp [Inside,Adj,d]; omega⟩
      by_cases h'' : b.2 < p.2
      · exact ⟨(b.1,b.2+1),by simp [Inside,Adj,d]; omega⟩
      exact ⟨(b.1,b.2-1),by simp [Inside,Adj,d]; omega⟩
    obtain ⟨t,it,adj,ht⟩ := next
    exact closed t b (ih t it ht) ib adj

/-- Once a stone has been placed, the game stops precisely at a full board. -/
theorem last_stone {m n : Nat} {a : State} (v : Valid m n a) (nonempty : ∃ p, a p) :
    (¬∃ x, Move m n a x) ↔ ∀ q, Inside m n q → a q := by
  constructor
  · intro terminal q iq
    obtain ⟨p,hp⟩ := nonempty
    apply connected _ p q (v p hp) iq hp
    intro b c hb ic adj
    exact Classical.byContradiction fun empty =>
      terminal ⟨_,place (p:=c) ⟨ic,empty,b,hb,adj⟩⟩
  · rintro full ⟨x,mx⟩
    obtain ⟨p,hp,hn⟩ := mx.2.1
    exact hn (full p (mx.2.2 p hp hn).1)

def diagonal8 : List Cell :=
  [(1,1),(2,2),(3,3),(4,4),(5,5),(6,6),(7,7),(8,8),
   (1,8),(2,7),(3,6),(4,5),(5,4),(6,3),(7,2),(8,1)]

theorem sixteen : diagonal8.length = 16 ∧ diagonal8.Nodup ∧
    ∀ p ∈ diagonal8, Opening 8 8 p := by
  refine ⟨rfl, by decide, ?_⟩
  intro p hp
  have d : ∀ q ∈ diagonal8, Inside 8 8 q ∧ (q.1 = q.2 ∨ q.1 + q.2 = 9) := by
    simp [diagonal8,Inside]
  exact squares (d p hp).1 (d p hp).2

end LinkStones
