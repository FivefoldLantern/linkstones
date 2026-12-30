import LinkStones.Four.Extend

namespace LinkStones.Four

/-- Two prefix descriptions may differ by blank columns at the left. -/
def aligned (p : Pos) (k : Nat) (q : Pos) (j : Nat) :=
  j ≤ k && sameB p (q.lift (k-j))

theorem aligned_ok {p q : Pos} {k j : Nat} (h : aligned p k q j = true) (t : Nat) :
    (p.pad k t).loss ↔ (q.pad j t).loss := by
  simp only [aligned,Bool.and_eq_true,decide_eq_true_eq] at h
  rw [sameB_ok h.2, lift_iff (q.pad j t) (k-j)]
  have he : j+(k-j)=k := Nat.add_sub_of_le h.1
  simp only [Pos.pad,Pos.lift,shift_or,shift_twice,he]

def contact (e g : Nat) (p u : Pos) (k : Nat) :=
  p.live &&& u.live == 0 &&
  ((near u.live &&& p.w) &&& g == near u.live &&& p.w) &&
  ((near p.live &&& u.w) &&& e == near p.live &&& u.w) &&
  p.live < 2^k && near p.live < 2^k

theorem contact_ok {e g k : Nat} {p u : Pos} (h : contact e g p u k = true) (t : Nat) :
    Fits e g p (u.pad k t) := by
  simp only [contact,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at h
  exact Fits.pad ⟨h.1.1.1.1,h.1.1.1.2,h.1.1.2⟩ h.1.2 h.2 t

structure Patch where
  fact : Fact
  reverse : Bool
  rest : Pos
  width : Nat

def Patch.src (x : Patch) := if x.reverse then x.fact.q else x.fact.p
def Patch.dst (x : Patch) := if x.reverse then x.fact.p else x.fact.q

def follows (q : Pos) (j : Nat) : List Patch → Pos → Nat → Bool
  | [], p, k => aligned p k q j
  | x :: xs, p, k =>
    let f := x.fact
    let u := x.rest
    let n := x.width
    !f.kill && aligned p k (x.src.join u) n &&
    contact f.e f.g x.src u n && contact f.e f.g x.dst u n &&
    follows q j xs (x.dst.join u) n

theorem follows_ok {q : Pos} {j : Nat} (xs : List Patch) {p : Pos} {k : Nat}
    (h : follows q j xs p k = true) (t : Nat) :
    (p.pad k t).loss ↔ (q.pad j t).loss := by
  induction xs generalizing p k with
  | nil => exact aligned_ok h _
  | cons x xs ih =>
    simp only [follows,Bool.and_eq_true,Bool.not_eq_true'] at h
    have s : Same x.fact.e x.fact.g x.fact.p x.fact.q := by
      simpa [h.1.1.1.1] using x.fact.checked
    have d : Same x.fact.e x.fact.g x.src x.dst := by
      unfold Patch.src Patch.dst
      split
      · exact fun _ a b => (s _ b a).symm
      · exact s
    rw [aligned_ok h.1.1.1.2 t, ← ih h.2]
    have hd := d _ (contact_ok h.1.1.2 t) (contact_ok h.1.2 t)
    simpa only [Pos.pad,Pos.join,Nat.or_assoc] using hd

/-- h columns that are still entirely white. -/
def strip (m : Nat) : Nat → Nat
  | 0 => 0
  | h+1 => (2^m-1) ||| (strip m h <<< 5)

theorem strip_add (m j t : Nat) : strip m (j+t) = strip m j ||| (strip m t <<< (5*j)) := by
  induction j with
  | zero => simp [strip]
  | succ j ih =>
    rw [Nat.succ_add,strip,ih,strip,shift_or,shift_twice,Nat.or_assoc,Nat.mul_succ]

structure Family where
  root : Pos
  width : Nat
  residue : Nat
  rank : Nat
  height : Nat

def Family.board (f : Family) (h : Nat) := f.root.pad f.width (strip f.height h)
def Family.stop (f : Family) (h : Nat) := 5*h + f.width
def modulus (m : Nat) := if m = 3 then 2 else 5
def Family.good (f : Family) (h : Nat) :=
  0 < h ∧ h % modulus f.height = f.residue % modulus f.height

theorem Family.append (f : Family) (j t : Nat) :
    f.board (j+t) = (f.board j).pad (f.stop j) (strip f.height t) := by
  simp only [Family.board,Family.stop,Pos.pad,strip_add,shift_or,shift_twice,Nat.or_assoc]

structure Line (ι : Type) where
  attack : Nat
  reply : Nat
  dst : ι
  take : Nat
  patches : List Patch

def lineOK {ι : Type} (tab : ι → Family) (f : Family) (l : Line ι) :=
  let y := (f.board 3).act l.attack 0
  let z := y.act l.reply 0
  let q := tab l.dst
  let d := l.take
  let n := f.stop 3
  (l.reply != 0 && l.reply &&& y.b == l.reply) &&
  near l.attack < 2^n && near l.reply < 2^n &&
  d ≤ 2 && (q.height == f.height &&
    f.residue % modulus f.height == (q.residue+d) % modulus f.height) &&
  (0 < d || q.rank < f.rank) &&
  follows (q.board (3-d)) (q.stop (3-d)) l.patches z n

def verified {ι : Type} (tab : ι → Family) (f : Family) (ls : List (Line ι)) :=
  every (f.board 3).b fun a => a == 0 ||
    ls.any (fun l => a == l.attack && lineOK tab f l)

def Small (f : Family) := ∀ h, f.good h → h < 3 → (f.board h).loss

theorem long_step {ι : Type} (tab : ι → Family) (f : Family) (ls : List (Line ι))
    (check : verified tab f ls = true) (u : Nat) (hu : f.good (3+u))
    (ih : ∀ j h, (tab j).good h →
      (h < 3+u ∨ (h = 3+u ∧ (tab j).rank < f.rank)) → ((tab j).board h).loss) :
    (f.board (3+u)).loss := by
  rw [Family.append]
  apply Pos.mk_loss
  intro a ha hy
  have hcheck := every_ok check a ha.2
  simp only [Bool.or_eq_true,beq_iff_eq,List.any_eq_true,Bool.and_eq_true] at hcheck
  obtain ⟨l,_,rfl,h⟩ := hcheck.resolve_left ha.1
  simp only [lineOK,Bool.and_eq_true,Bool.or_eq_true,bne_iff_ne,beq_iff_eq,
    decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨⟨hr,hrb⟩,ha'⟩,hr'⟩,hd⟩,⟨eq,mod5⟩⟩,lt⟩,path⟩ := h
  rw [Pos.pad_act _ ha'] at hy
  have bad := Pos.stop hy l.reply ⟨hr,hrb⟩
  rw [Pos.pad_act _ hr', follows_ok _ path, ← eq, ← Family.append] at bad
  apply bad
  apply ih
  · unfold Family.good at *
    rw [eq]
    unfold modulus at *
    by_cases hh : f.height = 3 <;> simp [hh] at hu mod5 ⊢ <;> omega
  · omega

theorem all_families {ι : Type} (tab : ι → Family)
    (base : ∀ i, Small (tab i))
    (proofs : ∀ i, ∃ ls, verified tab (tab i) ls = true)
    (i : ι) (h : Nat) (hg : (tab i).good h) : ((tab i).board h).loss := by
  by_cases small : h < 3
  · exact base i h hg small
  obtain ⟨ls,hls⟩ := proofs i
  obtain ⟨u,rfl⟩ : ∃ u, h = 3+u := ⟨h-3,by omega⟩
  apply long_step tab _ ls hls u hg
  intro j k hk hlt
  exact all_families tab base proofs j k hk
termination_by (h, (tab i).rank)
decreasing_by
  subst_vars
  rcases hlt with hlt|⟨rfl,hlt⟩
  · exact .left _ _ hlt
  · exact .right _ hlt

end LinkStones.Four
