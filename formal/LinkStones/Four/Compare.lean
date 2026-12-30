import LinkStones.Four.Game
/-!
A finite piece is compared against *every* admissible exterior. The
mask e bounds exterior whites accessible from inside. The mask g bounds
interior whites accessible from outside. This slightly more general
interface also handles singleton supports and isolated components.
-/
namespace LinkStones.Four

structure Pos where
  w : Nat
  b : Nat
deriving DecidableEq, Repr, Inhabited

def Pos.live (p : Pos) := p.w ||| p.b
def Pos.act (p : Pos) (s a : Nat) : Pos :=
  ⟨diff p.w (near s ||| a), diff p.b s ||| (p.w &&& (near s ||| a))⟩
def Pos.join (p u : Pos) : Pos := ⟨p.w ||| u.w, p.b ||| u.b⟩
def Pos.loss (p : Pos) := P p.w p.b

def Fits (e g : Nat) (p u : Pos) :=
  p.live &&& u.live = 0 ∧
  (near u.live &&& p.w) ⊑ g ∧
  (near p.live &&& u.w) ⊑ e

def Same (e g : Nat) (p q : Pos) :=
  ∀ u : Pos, Fits e g p u → Fits e g q u → ((p.join u).loss ↔ (q.join u).loss)
def Dead (e g : Nat) (p : Pos) :=
  ∀ u : Pos, Fits e g p u → ¬(p.join u).loss

def Matches (e g : Nat) (p q : Pos) :=
  ∀ a : Nat, a ⊑ (g &&& (p.w ||| q.w)) →
    ∀ t : Nat, t ⊑ q.b → (a ≠ 0 ∨ t ≠ 0) →
    let e' := diff e (near t)
    let q' := q.act t a
    Dead e' g q' ∨
      ∃ s, s ⊑ p.b ∧ (a ≠ 0 ∨ s ≠ 0) ∧ near s &&& e = near t &&& e ∧
        Same e' g (p.act s a) q'

theorem Pos.act_sub (p : Pos) (s a : Nat) : (p.act s a).live ⊑ p.live := by
  apply sub_iff.mpr
  intro i
  simp only [Pos.act,Pos.live,Nat.testBit_or,Nat.testBit_and,bitdiff,
    Bool.or_eq_true,Bool.and_eq_true]
  grind

theorem Fits.step {e g : Nat} {p u : Pos} (h : Fits e g p u) (s a v : Nat) :
    Fits (diff e (near s)) g (p.act s a) (u.act v (near s &&& e)) := by
  refine ⟨ez.mpr ?_,sub_iff.mpr ?_,sub_iff.mpr ?_⟩
  · intro i
    have h1 := sub_iff.mp (p.act_sub s a) i
    have h2 := sub_iff.mp (u.act_sub v (near s &&& e)) i
    have h3 := ez.mp h.1 i
    simp only [Nat.testBit_and,Bool.and_eq_true] at *
    grind
  · intro i
    have h1 := sub_iff.mp (near_mono (u.act_sub v (near s &&& e))) i
    have h2 := sub_iff.mp h.2.1 i
    have h3 := sub_iff.mp (diff_sub p.w (near s ||| a)) i
    simp only [Nat.testBit_and,Bool.and_eq_true] at h2 ⊢
    exact fun ht => h2 ⟨h1 ht.1,h3 ht.2⟩
  · intro i
    have h1 := sub_iff.mp (near_mono (p.act_sub s a)) i
    have h2 := sub_iff.mp h.2.2 i
    simp only [Pos.act,Nat.testBit_and,Nat.testBit_or,bitdiff,
      Bool.and_eq_true,Bool.or_eq_true] at h1 h2 ⊢
    grind

theorem Pos.sub_live {u : Pos} {v : Nat} (h : v ⊑ u.b) : v ⊑ u.live := by
  apply sub_iff.mpr
  intro i hi
  simp [Pos.live,Nat.testBit_or,sub_iff.mp h i hi]

theorem Fits.join_act {e g s v a : Nat} {p u : Pos} (h : Fits e g p u)
    (hs : s ⊑ p.b) (hv : v ⊑ u.b) (ha : a &&& p.w = near v &&& p.w) :
    (p.join u).act (s ||| v) 0 = (p.act s a).join (u.act v (near s &&& e)) := by
  have loc (i : Nat) :
      (p.b.testBit i = true → ¬v.testBit i = true) ∧
      (u.b.testBit i = true → ¬s.testBit i = true) ∧
      (p.w.testBit i = true → (a.testBit i = true ↔ (near v).testBit i = true)) ∧
      (u.w.testBit i = true → (near s).testBit i = true → e.testBit i = true) := by
    have h1 := sub_iff.mp hs i
    have h2 := sub_iff.mp hv i
    have h3 := ez.mp h.1 i
    have h4 := sub_iff.mp (near_mono (Pos.sub_live hs)) i
    have h5 := sub_iff.mp h.2.2 i
    have h6 := congrArg (fun x : Nat => x.testBit i = true) ha
    simp only [Pos.live,Nat.testBit_or,Nat.testBit_and,
      Bool.or_eq_true,Bool.and_eq_true] at *
    grind
  apply Pos.mk.injEq _ _ _ _ |>.mpr
  constructor <;> apply ext <;> intro i <;> have hloc := loc i <;>
    simp only [Pos.act,Pos.join,near_or,Nat.testBit_or,Nat.testBit_and,bitdiff,
      Nat.or_zero,Bool.and_eq_true,Bool.or_eq_true] <;> grind

theorem Pos.stop {p : Pos} (h : p.loss) (s : Nat) (hs : Legal p.b s) :
    ¬(p.act s 0).loss := by
  simpa only [Pos.loss,Pos.act,Nat.or_zero,W,B] using (unfoldP _ _).mp h s hs

theorem Pos.mk_loss {p : Pos} (h : ∀ s, Legal p.b s → ¬(p.act s 0).loss) :
    p.loss := by
  apply (unfoldP _ _).mpr
  simpa only [Pos.loss,Pos.act,Nat.or_zero,W,B] using h

theorem split_move {s b c : Nat} (h : Legal (b ||| c) s) :
    ∃ t v, t ⊑ b ∧ v ⊑ c ∧ (t ≠ 0 ∨ v ≠ 0) ∧ s = t ||| v := by
  have eq : s = (s &&& b) ||| (s &&& c) := by
    apply ext
    intro i
    have h1 := sub_iff.mp h.2 i
    simp only [Nat.testBit_or,Nat.testBit_and,Bool.and_eq_true,Bool.or_eq_true] at h1 ⊢
    grind
  refine ⟨_,_,?_,?_,?_,eq⟩
  · exact sub_iff.mpr fun i hi => (by simpa [Nat.testBit_and] using hi : s.testBit i = true ∧ _).2
  · exact sub_iff.mpr fun i hi => (by simpa [Nat.testBit_and] using hi : s.testBit i = true ∧ _).2
  · by_cases ht : s &&& b = 0
    · exact .inr fun hv => h.1 (by simpa [ht,hv] using eq)
    exact .inl ht

theorem join_legal {t v b c : Nat} (ht : t ⊑ b) (hv : v ⊑ c) (hn : t ≠ 0 ∨ v ≠ 0) :
    Legal (b ||| c) (t ||| v) := by
  constructor
  · intro h
    rcases hn with h'|h' <;> apply h' <;> apply ez.mpr <;> intro i hi <;>
      exact ez.mp h i (by simp [Nat.testBit_or,hi])
  apply sub_iff.mpr
  intro i
  have h1 := sub_iff.mp ht i
  have h2 := sub_iff.mp hv i
  simp only [Nat.testBit_or,Bool.or_eq_true]
  grind

theorem Fits.exposed {e g v : Nat} {p q u : Pos} (hp : Fits e g p u)
    (hq : Fits e g q u) (hv : v ⊑ u.b) :
    (near v &&& (p.w ||| q.w)) ⊑ (g &&& (p.w ||| q.w)) := by
  apply sub_iff.mpr
  intro i
  have h1 := sub_iff.mp hp.2.1 i
  have h2 := sub_iff.mp hq.2.1 i
  have h3 := sub_iff.mp (near_mono (Pos.sub_live hv)) i
  simp only [Nat.testBit_or,Nat.testBit_and,Bool.and_eq_true,Bool.or_eq_true] at *
  grind

theorem Matches.imp {e g : Nat} {p q u : Pos} (h : Matches e g p q)
    (hp : Fits e g p u) (hq : Fits e g q u)
    (hl : (p.join u).loss)
    (silent : ∀ v, Legal u.b v → near v &&& (p.w ||| q.w) = 0 →
      ¬(q.join (u.act v 0)).loss) : (q.join u).loss := by
  apply Pos.mk_loss
  intro z hz
  obtain ⟨t,v,ht,hv,hne,rfl⟩ := split_move (b:=q.b) (c:=u.b) hz
  let a := near v &&& (p.w ||| q.w)
  have ap : a &&& p.w = near v &&& p.w := by
    apply ext
    intro i
    simp only [a,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true]
    grind
  have aq : a &&& q.w = near v &&& q.w := by
    apply ext
    intro i
    simp only [a,Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true]
    grind
  rw [hq.join_act ht hv aq]
  by_cases act : a ≠ 0 ∨ t ≠ 0
  · rcases h a (hp.exposed hq hv) t ht act with hd|⟨s,hs,hn,he,heq⟩
    · exact hd _ (hq.step t a v)
    have ne : s ≠ 0 ∨ v ≠ 0 := by
      rcases hn with hn | hn
      · exact .inr fun h0 => hn (by simp [a,h0,near_zero])
      exact .inl hn
    have bad := Pos.stop hl _ (join_legal hs hv ne)
    rw [hp.join_act hs hv ap,he] at bad
    have ef : diff e (near s) = diff e (near t) := by
      unfold diff
      rw [Nat.and_comm e (near s),he,Nat.and_comm]
    have hf := hp.step s a v
    rw [ef,he] at hf
    exact fun hx => bad ((heq _ hf (hq.step t a v)).mpr hx)
  have ha : a = 0 := Classical.byContradiction (fun hn => act (.inl hn))
  have h0 : t = 0 := Classical.byContradiction (fun hn => act (.inr hn))
  have he := silent v ⟨hne.resolve_left (fun h => h h0),hv⟩ ha
  have eq : q.act t a = q := by simp [Pos.act,ha,h0,near_zero,diff]
  rw [eq,h0,near_zero,Nat.zero_and]
  exact he

theorem same_of_match {p q : Pos} {e g : Nat} (h : Matches e g p q)
    (k : Matches e g q p) : Same e g p q := by
  intro u hp hq
  let rec go (u : Pos) (hp : Fits e g p u) (hq : Fits e g q u) :
      (p.join u).loss ↔ (q.join u).loss := by
    have silent (v : Nat) (hv : Legal u.b v) (ha : near v &&& (p.w ||| q.w) = 0) :
        ((p.join (u.act v 0)).loss ↔ (q.join (u.act v 0)).loss) ∧
        ((p.join u).loss → ¬(p.join (u.act v 0)).loss) ∧
        ((q.join u).loss → ¬(q.join (u.act v 0)).loss) := by
      have step (r : Pos) (hr : Fits e g r u) (h0 : near v &&& r.w = 0) :
          Fits e g r (u.act v 0) ∧ ((r.join u).loss → ¬(r.join (u.act v 0)).loss) := by
        have eq : r.act 0 0 = r := by simp [Pos.act,near_zero,diff]
        have hf := hr.step 0 0 v
        refine ⟨by simpa [eq,near_zero,diff] using hf,?_⟩
        intro hr'
        have hm := Pos.stop hr' _ (join_legal (sub_zero r.b) hv.2 (.inr hv.1))
        rw [hr.join_act (sub_zero r.b) hv.2 (a:=0) (by rw [h0,Nat.zero_and]),eq,
          near_zero,Nat.zero_and] at hm
        exact hm
      have sp := step p hp (by
        apply ez.mpr
        intro i hi
        apply ez.mp ha i
        simp only [Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true] at *
        grind)
      have sq := step q hq (by
        apply ez.mpr
        intro i hi
        apply ez.mp ha i
        simp only [Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true] at *
        grind)
      exact ⟨go (u.act v 0) sp.1 sq.1, sp.2,sq.2⟩
    constructor
    · intro l
      apply h.imp hp hq l
      intro v hv ha hx
      have hh := silent v hv ha
      exact hh.2.1 l (hh.1.mpr hx)
    · intro l
      apply k.imp hq hp l
      intro v hv ha hx
      rw [Nat.or_comm q.w] at ha
      have hh := silent v hv ha
      exact hh.2.2 l (hh.1.mp hx)
  termination_by (u.w,u.b)
  decreasing_by simpa only [Pos.act,Nat.or_zero,W,B] using dec u.w hv
  exact go u hp hq

theorem dead_of_match {p : Pos} {e g r : Nat} (hr : Legal p.b r)
    (he : near r &&& e = 0) (h : Matches e g p (p.act r 0)) : Dead e g p := by
  intro u hp hl
  have hq : Fits e g (p.act r 0) u := by
    have hf := hp.step r 0 0
    have hu : u.act 0 0 = u := by simp [Pos.act,near_zero,diff]
    have de : diff e (near r) = e := diff_eq.mpr (by rw [Nat.and_comm,he])
    rwa [he,hu,de] at hf
  have both (v : Nat) (hv : v ⊑ u.b) (ha : near v &&& p.w = 0) :
      ¬((p.act r 0).join (u.act v 0)).loss := by
    have hm := Pos.stop hl _ (join_legal hr.2 hv (.inl hr.1))
    rwa [hp.join_act hr.2 hv (a:=0) (by rw [ha,Nat.zero_and]),he] at hm
  have bad := both 0 (sub_zero _) (by rw [near_zero,Nat.zero_and])
  have hu : u.act 0 0 = u := by simp [Pos.act,near_zero,diff]
  rw [hu] at bad
  apply bad
  apply h.imp hp hq hl
  intro v hv ha
  apply both _ hv.2
  apply ez.mpr
  intro i hi
  apply ez.mp ha i
  simp only [Nat.testBit_and,Nat.testBit_or,Bool.and_eq_true,Bool.or_eq_true] at *
  grind

end LinkStones.Four
