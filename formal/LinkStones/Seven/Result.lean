import LinkStones.Seven.Board0
import LinkStones.Seven.Board1
import LinkStones.Seven.Board2
import LinkStones.Seven.Board3
import LinkStones.Seven.Board4
import LinkStones.Seven.Board6
import LinkStones.Seven.Open

/-! Local virtual moves and their complete reply partitions.
In each branch b i yes no, i is a zero-based bit index. -/
namespace LinkStones.Seven
section
open Proof
local notation "b" => Proof.branch
local notation "u" => Proof.stone
local notation "e" => Proof.skip
local notation "v" => Proof.ref
set_option maxHeartbeats 2000000
set_option maxRecDepth 4000

theorem after8896 : Forces 0 ⟨34359444480,284704,293886⟩ :=
  certify 4096 (b 17 (b 5 (b 11 (b 14 (b 18 (v c0_1404) (v c0_1822)) (b 18 (u 16384) (v c0_1888))) (u 2048)) (b 11 (b 14 (b 18 (v c0_1404) (v c0_1822)) (b 18 (u 16384) (v c0_1888))) (b 14 (b 18 (v c0_1455) (v c0_1847)) (b 18 (u 16384) (v c0_1921))))) e) (by decide +kernel)

theorem after704 : Forces 0 ⟨34359706624,30752,31742⟩ :=
  certify 12288 (b 17 (b 5 (b 11 (b 14 (b 18 (v c0_1404) (v c0_1822)) (b 18 (u 16384) (v c0_1888))) (u 2048)) (b 11 (b 14 (b 18 (v c0_1404) (v c0_1822)) (b 18 (u 16384) (v c0_1888))) (b 14 (b 18 (v c0_1455) (v c0_1847)) (b 18 (u 16384) (v c0_1921))))) (b 18 (b 5 (b 11 (v c0_1494) (v c0_1565)) (b 11 (v c0_1494) (v c0_1760))) e)) (by decide +kernel)

theorem after8384 : Forces 0 ⟨34359444480,285216,293886⟩ :=
  certify 4608 (b 17 (b 5 (b 11 (b 14 (b 18 (v c0_1404) (v c0_1822)) (b 18 (u 16384) (v c0_1888))) (u 2048)) (b 11 (b 14 (b 18 (v c0_1404) (v c0_1822)) (b 18 (u 16384) (v c0_1888))) (b 14 (b 18 (v c0_1455) (v c0_1847)) (b 18 (u 16384) (v c0_1921))))) e) (by decide +kernel)

theorem after192 : Forces 0 ⟨34359723008,14880,15358⟩ :=
  certify 12800 (b 14 (b 5 (b 11 (b 17 (b 18 (v c0_1404) (v c0_1822)) (b 18 (v c0_1494) (v c0_1933))) (b 17 (u 2048) (b 18 (v c0_1565) (v c0_1948)))) (b 11 (b 17 (b 18 (v c0_1404) (v c0_1822)) (b 18 (v c0_1494) (v c0_1933))) (b 17 (b 18 (v c0_1455) (v c0_1847)) (b 18 (v c0_1760) (v c0_1954))))) (b 17 (b 5 (b 11 (b 18 (u 16384) (v c0_1888)) (u 2048)) (b 11 (b 18 (u 16384) (v c0_1888)) (b 18 (u 16384) (v c0_1921)))) (b 18 (u 16384) e))) (by decide +kernel)

theorem after8768 : Forces 0 ⟨34359444480,284832,293886⟩ :=
  certify 4096 (b 17 (b 5 (b 7 (b 11 (b 14 (b 18 (v c0_1404) (v c0_1822)) (b 18 (u 16384) (v c0_1888))) (u 2048)) (u 128)) (b 7 (b 11 (b 14 (b 18 (v c0_1404) (v c0_1822)) (b 18 (u 16384) (v c0_1888))) (b 14 (b 18 (v c0_1455) (v c0_1847)) (b 18 (u 16384) (v c0_1921)))) (u 128))) e) (by decide +kernel)

theorem after8832 : Forces 0 ⟨34359446528,282688,291804⟩ :=
  certify 4096 (b 11 (b 5 (b 6 (b 14 (b 17 (b 18 (v c0_1404) (v c0_1822)) (b 18 (v c0_1494) (v c0_1933))) (b 17 (b 18 (u 16384) (v c0_1888)) (b 18 (u 16384) (v c0_1982)))) (b 14 (b 17 (b 18 (v c0_1404) (v c0_1822)) (b 18 (v c0_1494) (v c0_1933))) (b 17 (b 18 (u 16384) (v c0_1888)) (b 18 (u 16384) (v c0_1982))))) (b 6 (b 14 (b 17 (b 18 (v c0_1404) (v c0_1822)) (b 18 (v c0_1494) (v c0_1933))) (b 17 (b 18 (u 16384) (v c0_1888)) (b 18 (u 16384) (v c0_1982)))) (b 14 (b 17 (b 18 (v c0_1404) (v c0_1822)) (b 18 (v c0_1494) (v c0_1933))) (b 17 (b 18 (u 16384) (v c0_1888)) (b 18 (u 16384) (v c0_1982)))))) (b 17 (b 5 (u 2048) (b 6 (b 14 (b 18 (v c0_1455) (v c0_1847)) (b 18 (u 16384) (v c0_1921))) (b 14 (b 18 (v c0_1455) (v c0_1847)) (b 18 (u 16384) (v c0_1921))))) e)) (by decide +kernel)

theorem after640 : Forces 0 ⟨34359708672,28736,29660⟩ :=
  certify 12288 (b 11 (b 5 (b 6 (b 14 (b 17 (b 18 (v c0_1404) (v c0_1822)) (b 18 (v c0_1494) (v c0_1933))) (b 17 (b 18 (u 16384) (v c0_1888)) (b 18 (u 16384) (v c0_1982)))) (b 14 (b 17 (b 18 (v c0_1404) (v c0_1822)) (b 18 (v c0_1494) (v c0_1933))) (b 17 (b 18 (u 16384) (v c0_1888)) (b 18 (u 16384) (v c0_1982))))) (b 6 (b 14 (b 17 (b 18 (v c0_1404) (v c0_1822)) (b 18 (v c0_1494) (v c0_1933))) (b 17 (b 18 (u 16384) (v c0_1888)) (b 18 (u 16384) (v c0_1982)))) (b 14 (b 17 (b 18 (v c0_1404) (v c0_1822)) (b 18 (v c0_1494) (v c0_1933))) (b 17 (b 18 (u 16384) (v c0_1888)) (b 18 (u 16384) (v c0_1982)))))) (b 17 (b 5 (u 2048) (b 6 (b 14 (b 18 (v c0_1455) (v c0_1847)) (b 18 (u 16384) (v c0_1921))) (b 14 (b 18 (v c0_1455) (v c0_1847)) (b 18 (u 16384) (v c0_1921))))) (b 18 (b 5 (v c0_1565) (v c0_1821)) e))) (by decide +kernel)

theorem after8320 : Forces 0 ⟨34359446528,283200,291804⟩ :=
  certify 4608 (b 11 (b 5 (b 6 (b 14 (b 17 (b 18 (v c0_1404) (v c0_1822)) (b 18 (v c0_1494) (v c0_1933))) (b 17 (b 18 (u 16384) (v c0_1888)) (b 18 (u 16384) (v c0_1982)))) (b 14 (b 17 (b 18 (v c0_1404) (v c0_1822)) (b 18 (v c0_1494) (v c0_1933))) (b 17 (b 18 (u 16384) (v c0_1888)) (b 18 (u 16384) (v c0_1982))))) (b 6 (b 14 (b 17 (b 18 (v c0_1404) (v c0_1822)) (b 18 (v c0_1494) (v c0_1933))) (b 17 (b 18 (u 16384) (v c0_1888)) (b 18 (u 16384) (v c0_1982)))) (b 14 (b 17 (b 18 (v c0_1404) (v c0_1822)) (b 18 (v c0_1494) (v c0_1933))) (b 17 (b 18 (u 16384) (v c0_1888)) (b 18 (u 16384) (v c0_1982)))))) (b 17 (b 5 (u 2048) (b 6 (b 14 (b 18 (v c0_1455) (v c0_1847)) (b 18 (u 16384) (v c0_1921))) (b 14 (b 18 (v c0_1455) (v c0_1847)) (b 18 (u 16384) (v c0_1921))))) e)) (by decide +kernel)

theorem after128 : Forces 0 ⟨34359725056,12864,13276⟩ :=
  certify 12800 (b 11 (b 5 (b 6 (b 14 (b 17 (b 18 (v c0_1404) (v c0_1822)) (b 18 (v c0_1494) (v c0_1933))) (b 17 (b 18 (u 16384) (v c0_1888)) (b 18 (u 16384) (v c0_1982)))) (b 14 (b 17 (b 18 (v c0_1404) (v c0_1822)) (b 18 (v c0_1494) (v c0_1933))) (b 17 (b 18 (u 16384) (v c0_1888)) (b 18 (u 16384) (v c0_1982))))) (b 6 (b 14 (b 17 (b 18 (v c0_1404) (v c0_1822)) (b 18 (v c0_1494) (v c0_1933))) (b 17 (b 18 (u 16384) (v c0_1888)) (b 18 (u 16384) (v c0_1982)))) (b 14 (b 17 (b 18 (v c0_1404) (v c0_1822)) (b 18 (v c0_1494) (v c0_1933))) (b 17 (b 18 (u 16384) (v c0_1888)) (b 18 (u 16384) (v c0_1982)))))) (b 14 (b 5 (b 6 (b 17 (u 2048) (b 18 (v c0_1565) (v c0_1948))) (b 17 (u 2048) (b 18 (v c0_1565) (v c0_1948)))) (b 6 (b 17 (b 18 (v c0_1455) (v c0_1847)) (b 18 (v c0_1760) (v c0_1954))) (b 17 (b 18 (v c0_1455) (v c0_1847)) (b 18 (v c0_1821) (v c0_1954))))) (b 17 (b 5 (u 2048) (b 6 (b 18 (u 16384) (v c0_1921)) (b 18 (u 16384) (v c0_1921)))) (b 18 (u 16384) e)))) (by decide +kernel)

theorem after8704 : Forces 0 ⟨34359446528,282752,291740⟩ :=
  certify 4096 (b 11 (b 5 (b 6 (b 7 (b 14 (b 17 (b 18 (v c0_1404) (v c0_1822)) (b 18 (v c0_1494) (v c0_1933))) (b 17 (b 18 (u 16384) (v c0_1888)) (b 18 (u 16384) (v c0_1982)))) (u 128)) (b 7 (b 14 (b 17 (b 18 (v c0_1404) (v c0_1822)) (b 18 (v c0_1494) (v c0_1933))) (b 17 (b 18 (u 16384) (v c0_1888)) (b 18 (u 16384) (v c0_1982)))) (u 128))) (b 6 (b 7 (b 14 (b 17 (b 18 (v c0_1404) (v c0_1822)) (b 18 (v c0_1494) (v c0_1933))) (b 17 (b 18 (u 16384) (v c0_1888)) (b 18 (u 16384) (v c0_1982)))) (u 128)) (b 7 (b 14 (b 17 (b 18 (v c0_1404) (v c0_1822)) (b 18 (v c0_1494) (v c0_1933))) (b 17 (b 18 (u 16384) (v c0_1888)) (b 18 (u 16384) (v c0_1982)))) (u 128)))) (b 17 (b 5 (u 2048) (b 6 (b 7 (b 14 (b 18 (v c0_1455) (v c0_1847)) (b 18 (u 16384) (v c0_1921))) (u 128)) (b 7 (b 14 (b 18 (v c0_1455) (v c0_1847)) (b 18 (u 16384) (v c0_1921))) (b 14 (b 18 (v c0_1455) (v c0_1847)) (b 18 (u 16384) (v c0_1921)))))) e)) (by decide +kernel)

theorem entry : Forces 0 ⟨34359737344,768,28⟩ :=
  certify 256 (b 5 (b 6 (b 7 (b 9 (b 13 (v c0_2069) (v c0_2317)) (b 13 (v c0_2069) (v c0_2473))) (b 9 (b 13 (v c0_2069) e) (b 13 (v c0_2069) e))) (b 7 (b 9 (b 13 (v c0_2316) (v c0_2369)) (b 13 (v c0_2316) (v c0_2627))) (b 9 (b 13 (v c0_2316) e) (b 13 (v c0_2316) e)))) (b 6 (b 7 (b 9 (b 13 (v after8896) (v after704)) (b 13 (v after8384) (v after192))) (b 9 (b 13 (v after8768) e) (b 13 (u 512) e))) (b 7 (b 9 (b 13 (v after8832) (v after640)) (b 13 (v after8320) (v after128))) (b 9 (b 13 (v after8704) e) (b 13 (u 512) e))))) (by decide +kernel)

theorem one : Geometry.Opening 5 1 (1,1) :=
  start 1 0 (b 1 (v c1_0) e) (by decide +kernel)

theorem two : Geometry.Opening 5 2 (1,1) :=
  start 2 0 (b 1 (b 5 (v c2_3) (v c2_5)) (b 5 (v c2_4) e)) (by decide +kernel)

theorem three : Geometry.Opening 5 3 (1,1) :=
  start 3 0 (b 1 (b 5 (v c3_12) (v c3_30)) (b 5 (v c3_24) e)) (by decide +kernel)

theorem four : Geometry.Opening 5 4 (2,1) :=
  start 4 1 (b 0 (b 2 (b 6 (v c4_43) (v c4_74)) (b 6 (v c4_70) (v c4_130))) (b 2 (b 6 (v c4_44) (v c4_109)) (b 6 (v c4_71) e))) (by decide +kernel)

theorem six : Geometry.Opening 5 6 (1,2) :=
  start 6 5 (b 0 (b 6 (b 10 (v c6_768) (v c6_1165)) (b 10 (v c6_923) (v c6_1326))) (b 6 (b 10 (v c6_769) (v c6_1166)) (b 10 (v c6_1140) e))) (by decide +kernel)



end

open Geometry

/-- The left edge of the 7-column window may see arbitrary play from
outside. Only the two guaranteed playable cells, three closed cells and
the entirely unexposed last five columns are used. -/
theorem bottomTail : BottomTail := by
  intro c hc a _ ha hbound x hx h4 h5
  have win : Window 0 c (c+6) := ⟨hc,by simp [width],by decide,by simp⟩
  have xmax : ∀ p, x p → p.2 ≤ c := by
    intro p hp
    rcases hx.reach hp with v|⟨q,hq,hqp⟩
    · by_cases he : p = (5,c)
      · subst p; exact Nat.le_refl _
      exact Nat.le_of_lt (hbound p v he)
    by_cases he : q = (5,c)
    · subst q
      have hn : p ≠ (5,c+1) := by rintro rfl; exact h5 hp
      unfold Adj at hqp
      dsimp at hqp
      change ¬p = (5,c+1) at hn
      have : ¬(p.1 = 5 ∧ p.2 = c+1) := fun u => hn (Prod.ext u.1 u.2)
      omega
    have := hbound q hq he
    unfold Adj at hqp
    omega
  apply entry win
  constructor
  · intro i hi hw
    change Has (diff full (2^10-1)) i at hw
    have h10 := ((diffH ..).mp hw).2
    simp only [Has,Nat.testBit_two_pow_sub_one,decide_eq_true_eq] at h10
    rintro (ho|⟨q,hq,hadj⟩)
    · have := xmax _ ho
      unfold atCell at this
      dsimp at this
      omega
    have := xmax q hq
    unfold Adj atCell at hadj
    dsimp at hadj
    omega
  · intro i hi hb
    have bm : ∀ j : Fin 35, Nat.testBit 768 j.val →
        j.val = 8 ∨ j.val = 9 := by decide
    have hb' : i = 8 ∨ i = 9 := bm ⟨i,win.bound hi⟩ hb
    refine ⟨win.inBoard.mp hi,?_,?_⟩
    · intro hu
      have := xmax _ hu
      unfold atCell at this
      dsimp at this
      omega
    rcases hb' with rfl|rfl
    · exact ⟨_,h4, .inl ⟨rfl,.inl rfl⟩⟩
    exact ⟨_,hx.1 _ ha, .inl ⟨rfl,.inl rfl⟩⟩
  intro i hi hq
  have qm : ∀ j : Fin 35, Nat.testBit 28 j.val →
      j.val = 2 ∨ j.val = 3 ∨ j.val = 4 := by decide
  have hq' : i = 2 ∨ i = 3 ∨ i = 4 := qm ⟨i,win.bound hi⟩ hq
  rcases hq' with rfl|rfl|rfl
  · exact .inr ⟨_,h4,.inr ⟨rfl,.inr rfl⟩⟩
  · exact .inl h4
  exact .inl (hx.1 _ ha)

end LinkStones.Seven
