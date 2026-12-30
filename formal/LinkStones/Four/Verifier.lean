import LinkStones.Four.Compare
import LinkStones.Four.Enumeration
/-!
Each witness below is a theorem, not a trusted index into a database.
Its fields specify exactly which local boards and which interfaces it proves.
-/
namespace LinkStones.Four

structure Fact where
  e : Nat
  g : Nat
  p : Pos
  q : Pos
  kill : Bool
  checked : if kill then Dead e g p else Same e g p q

def iso (e : Nat) (p : Pos) := diff p.b (near (p.w ||| e)) != 0

theorem iso_ok {e g : Nat} {p : Pos} (h : iso e p = true) : Dead e g p := by
  intro u hu
  let s := diff p.b (near (p.w ||| e))
  have hs : Legal (p.join u).b s := by
    refine ⟨by simpa [iso,s] using h,sub_iff.mpr ?_⟩
    intro i hi
    simp [Pos.join,Nat.testBit_or,sub_iff.mp (diff_sub _ _) i hi]
  have hh : (p.w ||| e) &&& near s = 0 := by
    apply adj_symm
    apply ez.mpr
    intro i hi
    simp [s,Nat.testBit_and,bitdiff] at hi
    grind
  have hx : (p.join u).w &&& near s = 0 := by
    apply ez.mpr
    intro i hi
    have h1 := ez.mp hh i
    have h2 := sub_iff.mp hu.2.2 i
    have h3 := sub_iff.mp (near_mono (Pos.sub_live (u:=p) (diff_sub p.b (near (p.w ||| e))))) i
    simp only [Pos.join,Nat.testBit_or,Nat.testBit_and,Bool.and_eq_true,Bool.or_eq_true] at *
    unfold s at *
    grind
  apply virtual hs
  intro t _ hk
  exact False.elim (hk (by rw [hx,Nat.and_zero]))

def sameB (p q : Pos) := p.w == q.w && p.b == q.b
theorem sameB_ok {p q : Pos} (h : sameB p q = true) : p = q := by
  cases p
  cases q
  simp [sameB] at *
  exact h

def Fact.applies (f : Fact) (e g : Nat) (p q : Pos) :=
  f.e == e && f.g == g && !f.kill &&
    ((sameB f.p p && sameB f.q q) || (sameB f.p q && sameB f.q p))

theorem Fact.same {f : Fact} {e g : Nat} {p q : Pos}
    (h : f.applies e g p q = true) : Same e g p q := by
  simp only [Fact.applies,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,Bool.not_eq_true'] at h
  obtain ⟨⟨⟨he,hg⟩,hk⟩,h|h⟩ := h
  · rw [← he, ← hg, ← sameB_ok h.1, ← sameB_ok h.2]
    simpa [hk] using f.checked
  · have H : Same f.e f.g f.p f.q := by simpa [hk] using f.checked
    rw [← he, ← hg, ← sameB_ok h.1, ← sameB_ok h.2]
    exact fun u x y => (H u y x).symm

def answer (e : Nat) (p : Pos) (a t s : Nat) :=
  s &&& p.b == s && (a != 0 || s != 0) && near s &&& e == near t &&& e

def hint (e g : Nat) (p q : Pos) (a t : Nat) (x : Nat × Fact) :=
  let e' := diff e (near t)
  let q' := q.act t a
  let f := x.2
  if f.kill then f.e == e' && f.g == g && sameB f.p q'
  else answer e p a t x.1 && f.applies e' g (p.act x.1 a) q'

def responds (e g : Nat) (p q : Pos) (ds : List (Nat × Fact)) (ids : List Nat) :=
  every (g &&& (p.w ||| q.w)) fun a =>
    every q.b fun t =>
      let e' := diff e (near t)
      let q' := q.act t a
      (a == 0 && t == 0) || iso e' q' ||
      ids.any (fun s => answer e p a t s && sameB (p.act s a) q') ||
      ds.any (hint e g p q a t)

theorem responds_ok {e g : Nat} {p q : Pos} {ds : List (Nat × Fact)} {ids : List Nat}
    (h : responds e g p q ds ids = true) : Matches e g p q := by
  intro a ha t ht hn
  have hh := every_ok (every_ok h a ha) t ht
  simp only [Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,List.any_eq_true] at hh
  rcases hh with ((hz|hi)|⟨s,_,hs,hq⟩)|⟨⟨s,f⟩,_,hf⟩
  · grind
  · exact .inl (iso_ok hi)
  · simp only [answer,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at hs
    refine .inr ⟨s,hs.1.1,hs.1.2,hs.2,?_⟩
    rw [sameB_ok hq]
    exact fun _ _ _ => Iff.rfl
  · simp only [hint] at hf
    split at hf
    · rename_i hk
      simp only [Bool.and_eq_true,beq_iff_eq] at hf
      left
      rw [← hf.1.1,← hf.1.2,← sameB_ok hf.2]
      simpa [hk] using f.checked
    simp only [answer,Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq,bne_iff_ne] at hf
    exact .inr ⟨s,hf.1.1.1,hf.1.1.2,hf.1.2,Fact.same hf.2⟩

def certifySame (e g : Nat) (p q : Pos) (ds : List (Nat × Fact)) (ids : List Nat)
    (ok : responds e g p q ds ids && responds e g q p ds ids := by decide +kernel) :
    Fact :=
  ⟨e,g,p,q,false,same_of_match (responds_ok (Bool.and_eq_true_iff.mp ok).1)
      (responds_ok (Bool.and_eq_true_iff.mp ok).2)⟩

def certifyDead (e g : Nat) (p : Pos) (r : Nat) (ds : List (Nat × Fact)) (ids : List Nat)
    (ok : (r != 0 && r &&& p.b == r && near r &&& e == 0 &&
      responds e g p (p.act r 0) ds ids) = true := by decide +kernel) : Fact :=
  ⟨e,g,p,p,true,by
    simp only [Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at ok
    exact dead_of_match ⟨ok.1.1.1,ok.1.1.2⟩ ok.1.2 (responds_ok ok.2)⟩

end LinkStones.Four
