import LinkStones.Geometry.Path

/-! A necessary condition on genuine replies after a corner opening.
This does not assume any computed outcome table or assert uniqueness. -/
namespace LinkStones.Eight
open Geometry
set_option maxHeartbeats 1000000

variable {m k : Nat} {a x y : State}

private theorem sumStep (mx : Move m m a x) (b : ∀ q, a q → q.1 + q.2 ≤ k) :
    ∀ q, x q → q.1 + q.2 ≤ k + 1 := by
  intro q hq
  rcases mx.reach hq with h|⟨p,hp,adj⟩
  · have := b q h
    omega
  have := b p hp
  unfold Adj at adj
  omega

/-- A diagonal marker may be tied for the largest coordinate sum.
One opposing turn increases that sum by at most one, while the next
marker increases it by two. -/
theorem bySum {k : Nat} {a : State} (va : Valid m m a) (stone : a (k,k))
    (bound : ∀ q, a q → q.1 + q.2 ≤ k+k) :
    Hit m m a (Forward true true (k,k)) := by
  intro z mz q hq fq
  have hi := va _ stone
  have iq := mz.valid va _ hq
  simp only [Inside] at hi iq
  simp only [Forward,Ahead,↓reduceIte] at fq
  have lt : k < m := by omega
  have maxz := sumStep mz bound
  have hp : Playable m m z (k+1,k+1) := by
    refine ⟨by simp [Inside]; omega,?_,q,hq,?_⟩
    · intro h
      have t := maxz _ h
      dsimp at t
      omega
    simp only [Adj]
    omega
  apply virtual hp
  have bound' : ∀ p, Put z (k+1,k+1) p → p.1+p.2 ≤ k+1+(k+1) := by
    rintro p (h|rfl)
    · have := maxz _ h
      omega
    exact Nat.le_refl _
  intro t mt u hu fresh
  apply bySum (k:=k+1) ((place hp).valid (mz.valid va)) (.inr rfl) bound' t mt u hu
  have no : ¬Adj (k,k) u := fun ad => fresh.2.2 ⟨_,mz.1 _ stone,ad⟩
  have yes := fresh.2.1
  simp only [Forward,Ahead,↓reduceIte,Adj] at no yes ⊢
  omega
termination_by m-k
decreasing_by omega

def corner : State := fun q => q = (1,1)

private theorem cornerValid (size : 2 ≤ m) : Valid m m corner := by
  rintro q rfl
  simp [Inside]
  omega

private theorem firstBound (mx : Move m m corner x) :
    ∀ q, x q → q.1+q.2 ≤ 3 :=
  sumStep (k:=2) mx (by rintro q rfl; exact Nat.le_refl _)

private theorem touches (mx : Move m m corner x) :
    Near x (2,2) := by
  obtain ⟨q,hq,hn⟩ := mx.2.1
  obtain ⟨iq,_,p,hp,adj⟩ := mx.2.2 q hq hn
  change p = (1,1) at hp
  subst p
  refine ⟨q,hq,?_⟩
  unfold Inside at iq
  simp only [Adj] at adj ⊢
  omega

/-- After every first attack at (1,1), any winning reply actually
places a stone at (2,2), regardless of additional simultaneous stones. -/
theorem mustInclude (size : 2 ≤ m) (mx : Move m m corner x)
    (my : Move m m x y) (ly : Losing m m y) :
    y (2,2) ∧ ¬x (2,2) := by
  have bound := firstBound mx
  have lim := sumStep my bound
  have vy := my.valid (mx.valid (cornerValid size))
  refine ⟨?_,fun h => by have t := bound _ h; dsimp at t; omega⟩
  apply Classical.byContradiction
  intro missing
  apply ly.exclusive
  have hp : Playable m m y (2,2) := by
    obtain ⟨q,hq,ha⟩ := touches mx
    exact ⟨by simp [Inside]; omega,missing,q,my.1 _ hq,ha⟩
  apply virtual hp
  have vb : ∀ q, Put y (2,2) q → q.1+q.2 ≤ 2+2 := by
    rintro q (h|rfl)
    · exact lim q h
    exact Nat.le_refl _
  intro t mt u hu fresh
  apply bySum ((place hp).valid vy) (.inr rfl) vb t mt u hu
  have no : ¬Adj (1,1) u := fun ad => fresh.2.2 ⟨_,my.1 _ (mx.1 _ rfl),ad⟩
  have yes := fresh.2.1
  simp only [Forward,Ahead,↓reduceIte,Adj] at no yes ⊢
  omega


/-- On 8×8 there is a winning reply to each attack. The actual
choice is among the supersets of (2,2) on the current frontier.
In particular a second reply cell can only be the other corner
neighbor or one of (1,3) and (3,1) reached through a chosen neighbor. -/
theorem cornerReplies8 (mx : Move 8 8 corner x) :
    Winning 8 8 x ∧
      ∀ z, Move 8 8 x z → Losing 8 8 z →
        (z (2,2) ∧ ¬x (2,2)) ∧
        ∀ p, z p → ¬x p → p ≠ (2,2) →
          p = (1,2) ∨ p = (2,1) ∨ (p = (1,3) ∧ x (1,2)) ∨ (p = (3,1) ∧ x (2,1)) := by
  have vx := mx.valid (cornerValid (by decide))
  constructor
  · obtain ⟨q,hq,hn⟩ := mx.2.1
    apply bySum (k:=1) (cornerValid (m:=8) (by decide)) rfl
      (by rintro p rfl; exact Nat.le_refl _) x mx q hq
    obtain ⟨iq,_,p,hp,adj⟩ := mx.2.2 q hq hn
    change p = (1,1) at hp
    subst p
    unfold Inside at iq
    simp only [Forward,Ahead,↓reduceIte,Adj] at adj ⊢
    omega
  intro z mz lz
  refine ⟨mustInclude (by decide) mx mz lz,?_⟩
  intro p hp hn ne
  obtain ⟨ip,_,q,hq,ad⟩ := mz.2.2 p hp hn
  have iq := vx _ hq
  have lim := firstBound mx _ hq
  have nc : p ≠ (1,1) := by rintro rfl; exact hn (mx.1 _ rfl)
  have h12 : q = (1,2) → x (1,2) := fun e => e ▸ hq
  have h21 : q = (2,1) → x (2,1) := fun e => e ▸ hq
  simp only [Inside,Adj,Ne,Prod.ext_iff] at ip iq ad ne nc h12 h21 ⊢
  by_cases e : p.1 = 1 ∧ p.2 = 3
  · exact .inr (.inr (.inl ⟨e,h12 (by omega)⟩))
  by_cases e' : p.1 = 3 ∧ p.2 = 1
  · exact .inr (.inr (.inr ⟨e',h21 (by omega)⟩))
  have hsmall : (p.1 = 1 ∧ p.2 = 2) ∨ (p.1 = 2 ∧ p.2 = 1) := by omega
  exact hsmall.imp_right Or.inl

end LinkStones.Eight
