import LinkStones.Four.Grid
import LinkStones.Short.Check

/-! Six families and 34 responses for the even-width three-row case.
Two untouched columns are included in the fixed prefix of each family. -/
namespace LinkStones.Four.Three
open Geometry Short
set_option maxHeartbeats 4000000

section
local notation "o" => Cert.skip
local notation "z" => Cert.isolated
local notation "r" => Cert.cite
local notation "j" => Cert.split
private theorem small0 : ¬P 240123904 2260992 :=
  win 2260992 (j 26 z (j 20 z (j 22 z o))) (by decide +kernel)
private theorem small1 : ¬P 100663296 137363456 :=
  win 136314880 (j 26 z o) (by decide +kernel)
private theorem small2 : ¬P 101711872 136347648 :=
  win 136347648 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem small3 : ¬P 242221056 229376 :=
  win 131072 (j 22 (j 16 (j 15 (r small1) (r small2)) z) o) (by decide +kernel)
private theorem small4 : ¬P 201326592 39845888 :=
  win 35651584 (j 26 z o) (by decide +kernel)
private theorem small5 : ¬P 205520896 35782656 :=
  win 35782656 (j 22 z (j 26 z o)) (by decide +kernel)
private theorem small6 : ¬P 234881024 7340032 :=
  win 2097152 (j 26 z o) (by decide +kernel)
private theorem small7 : ¬P 236978176 5308416 :=
  win 5308416 (j 21 z (j 25 z (j 27 z o))) (by decide +kernel)
private theorem small8 : ¬P 242352128 102400 :=
  win 36864 (j 20 (j 16 (j 17 (r small4) (r small5)) z) (j 17 (j 16 (r small6) (r small7)) o)) (by decide +kernel)
private theorem small9 : ¬P 242253824 197632 :=
  win 132096 (j 22 (j 16 (j 15 (r small1) (r small2)) z) (j 15 (j 16 (r small6) (r small7)) o)) (by decide +kernel)
private theorem small10 : ¬P 242455552 2208 :=
  win 2208 (j 16 (j 10 (j 12 (r small0) z) z) (j 10 (j 12 (r small3) (r small8)) (j 12 (r small9) o))) (by decide +kernel)
private theorem small11 : ¬P 235929600 6324224 :=
  win 2129920 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem small12 : ¬P 242286592 165888 :=
  win 133120 (j 22 (j 16 (j 15 (r small1) (r small2)) z) (j 16 (j 15 (r small6) (r small11)) o)) (by decide +kernel)
private theorem small13 : ¬P 239075328 3276800 :=
  win 2228224 (j 26 z (j 22 z o)) (by decide +kernel)
private theorem small14 : ¬P 242417664 38912 :=
  win 38912 (j 20 (j 16 (j 17 (r small4) (r small5)) z) (j 16 (j 17 (r small6) (r small13)) (j 17 (r small7) o))) (by decide +kernel)
private theorem small15 : ¬P 242319360 134144 :=
  win 134144 (j 22 (j 16 (j 15 (r small1) (r small2)) z) (j 15 (j 16 (r small6) (r small7)) (j 16 (r small11) o))) (by decide +kernel)
private theorem small16 : ¬P 242457600 224 :=
  win 160 (j 10 (j 6 (j 12 (r small12) (r small14)) z) (j 12 (j 6 (r small15) z) o)) (by decide +kernel)
private theorem small17 : ¬P 205524992 35784832 :=
  win 35651584 (j 22 z (j 26 z o)) (by decide +kernel)
private theorem small18 : ¬P 239079424 3278976 :=
  win 2097152 (j 26 z (j 22 z o)) (by decide +kernel)
private theorem small19 : ¬P 205651968 35721216 :=
  win 35651584 (j 22 z (j 26 z o)) (by decide +kernel)
private theorem small20 : ¬P 205656064 35719296 :=
  win 35653760 (j 22 z (j 12 z (j 26 z o))) (by decide +kernel)
private theorem small21 : ¬P 242421760 34944 :=
  win 32768 (j 16 (j 7 z (j 11 z (j 20 (r small17) (r small18)))) (j 20 (j 7 (j 11 (r small19) z) (j 11 z (r small20))) o)) (by decide +kernel)
private theorem small22 : ¬P 241303552 1118208 :=
  win 4096 (j 17 (j 20 (j 16 (r small4) z) (j 16 (r small6) (r small7))) o) (by decide +kernel)
private theorem small23 : ¬P 242421888 34884 :=
  win 32836 (j 16 (j 7 z (j 11 z (j 20 (r small17) (r small18)))) (j 20 (j 7 (j 11 (r small19) z) (j 11 z (r small20))) (j 7 (j 11 (r small22) z) o))) (by decide +kernel)
private theorem small24 : ¬P 242457728 100 :=
  win 32 (j 10 (j 2 (j 6 (r small21) z) (j 6 z (r small23))) o) (by decide +kernel)
private theorem small25 : ¬P 101712896 136349728 :=
  win 136314880 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem small26 : ¬P 235930624 6326304 :=
  win 2097152 (j 26 z (j 20 z o)) (by decide +kernel)
private theorem small27 : ¬P 101744640 136381440 :=
  win 136314880 (j 20 z (j 26 z o)) (by decide +kernel)
private theorem small28 : ¬P 101745664 136382496 :=
  win 136316960 (j 20 z (j 10 z (j 26 z o))) (by decide +kernel)
private theorem small29 : ¬P 242320384 133152 :=
  win 131072 (j 16 (j 5 z (j 11 z (j 22 (r small25) (r small26)))) (j 22 (j 5 (j 11 (r small27) z) (j 11 z (r small28))) o)) (by decide +kernel)
private theorem small30 : ¬P 238059520 4260864 :=
  win 1024 (j 15 (j 22 (j 16 (r small1) z) (j 16 (r small6) (r small7))) o) (by decide +kernel)
private theorem small31 : ¬P 242320416 133185 :=
  win 131137 (j 16 (j 5 z (j 11 z (j 22 (r small25) (r small26)))) (j 22 (j 5 (j 11 (r small27) z) (j 11 z (r small28))) (j 5 (j 11 (r small30) z) o))) (by decide +kernel)
private theorem small32 : ¬P 242457632 193 :=
  win 128 (j 12 (j 0 (j 6 (r small29) z) (j 6 z (r small31))) o) (by decide +kernel)
private theorem small33 : P 242457760 69 :=
  lose (j 6 (j 0 (j 2 (r small10) z) z) (j 0 (j 2 (r small16) (r small24)) (j 2 (r small32) o))) (by decide +kernel)
private theorem small34 : ¬P 3145728 4292608 :=
  win 4259840 (j 21 z o) (by decide +kernel)
private theorem small35 : ¬P 3178496 4260864 :=
  win 4260864 (j 15 z (j 21 z o)) (by decide +kernel)
private theorem small36 : ¬P 7340032 229376 :=
  win 65536 (j 21 z o) (by decide +kernel)
private theorem small37 : ¬P 7372800 197632 :=
  win 66560 (j 21 z (j 15 z o)) (by decide +kernel)
private theorem small38 : ¬P 7571456 5184 :=
  win 4160 (j 17 (j 11 (j 10 (r small34) (r small35)) z) (j 11 (j 10 (r small36) (r small37)) o)) (by decide +kernel)
private theorem small39 : ¬P 6291456 1245184 :=
  win 1114112 (j 21 z o) (by decide +kernel)
private theorem small40 : ¬P 6422528 1118208 :=
  win 1118208 (j 17 z (j 21 z o)) (by decide +kernel)
private theorem small41 : ¬P 7471104 102400 :=
  win 69632 (j 21 z (j 17 z o)) (by decide +kernel)
private theorem small42 : ¬P 7405568 165888 :=
  win 165888 (j 16 z (j 20 z (j 22 z o))) (by decide +kernel)
private theorem small43 : ¬P 7575552 1216 :=
  win 1216 (j 15 (j 11 (j 12 (r small39) (r small40)) z) (j 11 (j 12 (r small36) (r small41)) (j 12 (r small42) o))) (by decide +kernel)
private theorem small44 : ¬P 7572480 4192 :=
  win 4192 (j 17 (j 11 (j 10 (r small34) (r small35)) z) (j 10 (j 11 (r small36) (r small42)) (j 11 (r small37) o))) (by decide +kernel)
private theorem small45 : ¬P 7503872 70656 :=
  win 70656 (j 21 z (j 15 z (j 17 z o))) (by decide +kernel)
private theorem small46 : ¬P 7576576 224 :=
  win 64 (j 11 (j 5 (j 7 (r small45) z) z) o) (by decide +kernel)
private theorem small47 : P 7576640 162 :=
  lose (j 5 (j 1 (j 7 (r small38) (r small43)) z) (j 7 (j 1 (r small44) z) (j 1 (r small46) o))) (by decide +kernel)
private theorem small48 : ¬P 242451456 6176 :=
  win 2080 (j 16 (j 10 (j 12 (r small0) z) z) (j 10 (j 12 (r small3) (r small8)) o)) (by decide +kernel)
private theorem small49 : ¬P 242453504 4192 :=
  win 32 (j 10 (j 6 (j 12 (r small12) (r small14)) z) o) (by decide +kernel)
private theorem small50 : P 242453536 4161 :=
  lose (j 6 (j 0 (j 12 (r small29) (r small48)) z) (j 12 (j 0 z (r small31)) (j 0 (r small49) o))) (by decide +kernel)
private theorem small51 : ¬P 242454528 3200 :=
  win 2176 (j 16 (j 10 (j 12 (r small0) z) z) (j 12 (j 10 (r small3) (r small9)) o)) (by decide +kernel)
private theorem small52 : ¬P 242456576 1216 :=
  win 128 (j 12 (j 6 (j 10 (r small12) (r small15)) z) o) (by decide +kernel)
private theorem small53 : P 242456704 1092 :=
  lose (j 6 (j 2 (j 10 (r small21) (r small51)) z) (j 10 (j 2 z (r small23)) (j 2 (r small52) o))) (by decide +kernel)
private theorem small54 : ¬P 3178528 4260929 :=
  win 4259840 (j 15 z (j 21 z o)) (by decide +kernel)
private theorem small55 : ¬P 7372832 197697 :=
  win 65536 (j 21 z (j 15 z o)) (by decide +kernel)
private theorem small56 : ¬P 3179520 4261920 :=
  win 4259840 (j 15 z (j 21 z o)) (by decide +kernel)
private theorem small57 : ¬P 3179552 4261953 :=
  win 4259905 (j 15 z (j 5 z (j 21 z o))) (by decide +kernel)
private theorem small58 : ¬P 7572512 4161 :=
  win 4096 (j 11 (j 0 z (j 6 z (j 17 (r small54) (r small55)))) (j 17 (j 0 (j 6 (r small56) z) (j 6 z (r small57))) o)) (by decide +kernel)
private theorem small59 : ¬P 7569408 7168 :=
  win 4096 (j 17 (j 11 (j 10 (r small34) (r small35)) z) o) (by decide +kernel)
private theorem small60 : ¬P 7573504 3200 :=
  win 1152 (j 15 (j 11 (j 12 (r small39) (r small40)) z) (j 12 (j 11 (r small36) (r small42)) o)) (by decide +kernel)
private theorem small61 : ¬P 7576608 193 :=
  win 65 (j 11 (j 5 (j 7 (r small45) z) z) (j 5 (j 7 (r small59) (r small60)) o)) (by decide +kernel)
private theorem small62 : ¬P 3178497 4260898 :=
  win 4260864 (j 15 z (j 21 z o)) (by decide +kernel)
private theorem small63 : ¬P 7372801 197666 :=
  win 66560 (j 21 z (j 15 z o)) (by decide +kernel)
private theorem small64 : ¬P 3179521 4261922 :=
  win 4259840 (j 15 z (j 21 z o)) (by decide +kernel)
private theorem small65 : ¬P 7572513 4162 :=
  win 4160 (j 5 z (j 11 (j 1 z (j 17 (r small62) (r small63))) (j 17 (j 1 z (r small64)) o))) (by decide +kernel)
private theorem small66 : P 7576673 130 :=
  lose (j 1 (j 7 (r small58) (r small61)) (j 7 (r small65) o)) (by decide +kernel)
private theorem small67 : ¬P 6422656 1118276 :=
  win 1114112 (j 17 z (j 21 z o)) (by decide +kernel)
private theorem small68 : ¬P 7471232 102468 :=
  win 65536 (j 21 z (j 17 z o)) (by decide +kernel)
private theorem small69 : ¬P 6426624 1116288 :=
  win 1114112 (j 17 z (j 21 z o)) (by decide +kernel)
private theorem small70 : ¬P 6426752 1116228 :=
  win 1114180 (j 17 z (j 7 z (j 21 z o))) (by decide +kernel)
private theorem small71 : ¬P 7575680 1092 :=
  win 1024 (j 11 (j 2 z (j 6 z (j 15 (r small67) (r small68)))) (j 15 (j 2 (j 6 (r small69) z) (j 6 z (r small70))) o)) (by decide +kernel)
private theorem small72 : ¬P 7570432 6176 :=
  win 4128 (j 17 (j 11 (j 10 (r small34) (r small35)) z) (j 10 (j 11 (r small36) (r small42)) o)) (by decide +kernel)
private theorem small73 : ¬P 7576704 100 :=
  win 68 (j 11 (j 5 (j 7 (r small45) z) z) (j 7 (j 5 (r small59) (r small72)) o)) (by decide +kernel)
private theorem small74 : ¬P 6422532 1118338 :=
  win 1118208 (j 17 z (j 21 z o)) (by decide +kernel)
private theorem small75 : ¬P 7471108 102530 :=
  win 69632 (j 21 z (j 17 z o)) (by decide +kernel)
private theorem small76 : ¬P 6426628 1116290 :=
  win 1114112 (j 17 z (j 21 z o)) (by decide +kernel)
private theorem small77 : ¬P 7575684 1090 :=
  win 1088 (j 7 z (j 11 (j 1 z (j 15 (r small74) (r small75))) (j 15 (j 1 z (r small76)) o))) (by decide +kernel)
private theorem small78 : P 7576772 34 :=
  lose (j 1 (j 5 (r small71) (r small73)) (j 5 (r small77) o)) (by decide +kernel)
private theorem small79 : ¬P 234496 2208 :=
  win 2208 (j 16 z (j 10 z (j 12 z o))) (by decide +kernel)
private theorem small80 : ¬P 98304 134144 :=
  win 133120 (j 16 z o) (by decide +kernel)
private theorem small81 : ¬P 99328 133152 :=
  win 133152 (j 10 z (j 16 z o)) (by decide +kernel)
private theorem small82 : ¬P 236544 224 :=
  win 128 (j 12 (j 6 (j 5 (r small80) (r small81)) z) o) (by decide +kernel)
private theorem small83 : ¬P 196608 38912 :=
  win 34816 (j 16 z o) (by decide +kernel)
private theorem small84 : ¬P 200704 34944 :=
  win 34944 (j 12 z (j 16 z o)) (by decide +kernel)
private theorem small85 : ¬P 229376 7168 :=
  win 2048 (j 16 z o) (by decide +kernel)
private theorem small86 : ¬P 231424 5184 :=
  win 5184 (j 11 z (j 15 z (j 17 z o))) (by decide +kernel)
private theorem small87 : ¬P 236672 100 :=
  win 36 (j 10 (j 6 (j 7 (r small83) (r small84)) z) (j 7 (j 6 (r small85) (r small86)) o)) (by decide +kernel)
private theorem small88 : ¬P 236576 193 :=
  win 129 (j 12 (j 6 (j 5 (r small80) (r small81)) z) (j 5 (j 6 (r small85) (r small86)) o)) (by decide +kernel)
private theorem small89 : P 236704 69 :=
  lose (j 6 (j 0 (j 2 (r small79) z) z) (j 0 (j 2 (r small82) (r small87)) (j 2 (r small88) o))) (by decide +kernel)
end

inductive I where | a | b | c | d | e | f
def family : I → Family
  | .a => ⟨⟨236704, 69⟩, 20, 2, 11, 3⟩
  | .b => ⟨⟨236608, 162⟩, 20, 1, 10, 3⟩
  | .c => ⟨⟨7572512, 4161⟩, 25, 1, 12, 3⟩
  | .d => ⟨⟨7575680, 1092⟩, 25, 1, 12, 3⟩
  | .e => ⟨⟨236641, 130⟩, 20, 1, 11, 3⟩
  | .f => ⟨⟨236740, 34⟩, 20, 1, 11, 3⟩

theorem first : ∀ i, Small (family i) := by
  intro i
  cases i
  · intro h hg hh
    change 0 < h ∧ h%2 = 2%2 at hg
    have he : h = 2 := by omega
    subst h
    exact small33
  · intro h hg hh
    change 0 < h ∧ h%2 = 1%2 at hg
    have he : h = 1 := by omega
    subst h
    exact small47
  · intro h hg hh
    change 0 < h ∧ h%2 = 1%2 at hg
    have he : h = 1 := by omega
    subst h
    exact small50
  · intro h hg hh
    change 0 < h ∧ h%2 = 1%2 at hg
    have he : h = 1 := by omega
    subst h
    exact small53
  · intro h hg hh
    change 0 < h ∧ h%2 = 1%2 at hg
    have he : h = 1 := by omega
    subst h
    exact small66
  · intro h hg hh
    change 0 < h ∧ h%2 = 1%2 at hg
    have he : h = 1 := by omega
    subst h
    exact small78

def playa : List (Line I) := [
  ⟨69, 2208, .a, 2, []⟩,
  ⟨68, 2209, .a, 2, []⟩,
  ⟨65, 2212, .a, 2, []⟩,
  ⟨64, 2213, .a, 2, []⟩,
  ⟨5, 160, .b, 1, []⟩,
  ⟨4, 128, .c, 1, []⟩,
  ⟨1, 32, .d, 1, []⟩]
def playb : List (Line I) := [
  ⟨162, 5184, .b, 2, []⟩,
  ⟨160, 5186, .b, 2, []⟩,
  ⟨130, 4160, .c, 2, []⟩,
  ⟨128, 4162, .c, 2, []⟩,
  ⟨34, 1088, .d, 2, []⟩,
  ⟨32, 1090, .d, 2, []⟩,
  ⟨2, 64, .a, 1, []⟩]
def del1 : Fact := certifySame 32768 0 ⟨32,1089⟩ ⟨0,0⟩ [] []
def playc : List (Line I) := [
  ⟨4161, 133152, .c, 2, []⟩,
  ⟨4160, 133153, .c, 2, []⟩,
  ⟨4097, 133216, .c, 2, []⟩,
  ⟨4096, 133120, .e, 2, [⟨del1, false, ⟨248272420864, 4259840⟩, 40⟩]⟩,
  ⟨65, 2080, .a, 1, []⟩,
  ⟨64, 2081, .a, 1, []⟩,
  ⟨1, 32, .b, 0, []⟩]
def del2 : Fact := certifySame 131072 0 ⟨128,4164⟩ ⟨0,0⟩ [] []
def playd : List (Line I) := [
  ⟨1092, 34944, .d, 2, []⟩,
  ⟨1088, 34948, .d, 2, []⟩,
  ⟨1028, 35008, .d, 2, []⟩,
  ⟨1024, 34816, .f, 2, [⟨del2, false, ⟨248275664896, 1114112⟩, 40⟩]⟩,
  ⟨68, 2176, .a, 1, []⟩,
  ⟨64, 2180, .a, 1, []⟩,
  ⟨4, 128, .b, 0, []⟩]
def del3 : Fact := certifySame 1024 0 ⟨1,34⟩ ⟨0,0⟩ [] []
def playe : List (Line I) := [
  ⟨130, 4161, .c, 2, []⟩,
  ⟨128, 4160, .e, 2, [⟨del3, false, ⟨7758513152, 133120⟩, 35⟩]⟩,
  ⟨2, 65, .a, 1, []⟩]
def del4 : Fact := certifySame 4096 0 ⟨4,130⟩ ⟨0,0⟩ [] []
def playf : List (Line I) := [
  ⟨34, 1092, .d, 2, []⟩,
  ⟨32, 1088, .f, 2, [⟨del4, false, ⟨7758614528, 34816⟩, 35⟩]⟩,
  ⟨2, 68, .a, 1, []⟩]

theorem rest : ∀ i, ∃ ls, verified family (family i) ls = true := by
  intro i
  cases i
  · exact ⟨playa, by decide +kernel⟩
  · exact ⟨playb, by decide +kernel⟩
  · exact ⟨playc, by decide +kernel⟩
  · exact ⟨playd, by decide +kernel⟩
  · exact ⟨playe, by decide +kernel⟩
  · exact ⟨playf, by decide +kernel⟩

theorem even (n : Nat) (hn : 4 ≤ n) (p : n%2 = 0) :
    Opening 3 n (2,1) := by
  by_cases h : n = 4
  · subst n
    exact (opening_iff (m:=3) (by decide) (by unfold Inside; decide)).mpr small89
  obtain ⟨u,rfl⟩ : ∃ u, n = 4+u := ⟨n-4, by omega⟩
  apply (opening_iff (m:=3) (by decide) (by simp [Inside]; omega)).mpr
  rw [start_add (by decide)]
  exact all_families family first rest .a u (by change 0 < u ∧ u%2 = 2%2; omega)

end LinkStones.Four.Three
