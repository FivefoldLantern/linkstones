import LinkStones.Geometry.Core

namespace LinkStones.Geometry

def mirror (m : Nat) (p : Cell) : Cell := (m + 1 - p.1, p.2)
def flipRows (m : Nat) (a : State) : State := fun p => ∃ q, a q ∧ mirror m q = p

variable {m n : Nat} {a x : State} {p q : Cell}

theorem Inside.mirror_mem (h : Inside m n p) : Inside m n (mirror m p) := by
  simp only [Inside, mirror] at *
  omega

theorem Inside.mirror_twice (h : Inside m n p) : mirror m (mirror m p) = p := by
  refine Prod.ext ?_ rfl
  simp only [Inside, mirror] at *
  omega

theorem Valid.flip (h : Valid m n a) : Valid m n (flipRows m a) := by
  rintro _ ⟨q,hq,rfl⟩
  exact (h q hq).mirror_mem

theorem Valid.flip_flip (h : Valid m n a) : flipRows m (flipRows m a) = a := by
  funext p
  apply propext
  constructor
  · rintro ⟨_,⟨q,hq,rfl⟩,rfl⟩
    rwa [(h q hq).mirror_twice]
  · exact fun hp => ⟨_,⟨p,hp,rfl⟩,(h p hp).mirror_twice⟩

theorem Adj.mirror_adj (h : Adj p q) (hp : Inside m n p) (hq : Inside m n q) :
    Adj (mirror m p) (mirror m q) := by
  simp only [Inside, mirror, Adj] at *
  omega

theorem Move.flip (h : Move m n a x) (v : Valid m n a) :
    Move m n (flipRows m a) (flipRows m x) := by
  refine ⟨?_,?_,?_⟩
  · rintro _ ⟨q,hq,rfl⟩
    exact ⟨_,h.1 q hq,rfl⟩
  · obtain ⟨b,hb,hn⟩ := h.2.1
    refine ⟨_,⟨b,hb,rfl⟩,?_⟩
    rintro ⟨q,hq,eq⟩
    have eq' := congrArg (mirror m) eq
    rw [(v q hq).mirror_twice, (h.valid v b hb).mirror_twice] at eq'
    exact hn (eq' ▸ hq)
  · rintro _ ⟨q,hq,rfl⟩ hn
    obtain ⟨hi,_,b,hb,had⟩ := h.2.2 q hq (fun ha => hn ⟨_,ha,rfl⟩)
    exact ⟨hi.mirror_mem, hn, _, ⟨b,hb,rfl⟩, had.mirror_adj (v b hb) hi⟩

theorem Losing.flip (h : Losing m n a) (v : Valid m n a) :
    Losing m n (flipRows m a) := by
  induction h using Losing.rec (motive_2 := fun a _ => Valid m n a → Winning m n (flipRows m a))
  · rename_i f ih
    apply Losing.intro
    intro x hx
    have h' := hx.flip v.flip
    rw [v.flip_flip] at h'
    have w := ih _ h' (h'.valid v)
    rwa [(hx.valid v.flip).flip_flip] at w
  · rename_i h
    intro _ ih va
    exact ⟨_,h.flip va,ih (h.valid va)⟩

theorem Winning.flip (h : Winning m n a) (v : Valid m n a) :
    Winning m n (flipRows m a) := by
  obtain ⟨_,hy,l⟩ := h
  exact ⟨_,hy.flip v,l.flip (hy.valid v)⟩

theorem tail_of_bottom (bottom : BottomTail) : Tail := by
  rintro c r hc (rfl|rfl) a hv hp hd x hx hq hr
  · have ww := bottom c hc (flipRows 5 a) hv.flip ⟨_,hp,rfl⟩ (by
      rintro _ ⟨q,ha,rfl⟩ hn
      exact hd q ha (by rintro rfl; exact hn rfl)) _ (hx.flip hv) ⟨_,hq,rfl⟩ (by
        rintro ⟨q,ha,he⟩
        have eq := congrArg (mirror 5) he
        rw [(hx.valid hv q ha).mirror_twice] at eq
        subst q
        exact hr ha)
    have w := ww.flip (hx.valid hv).flip
    rwa [(hx.valid hv).flip_flip] at w
  · exact bottom c hc a hv hp hd x hx hq hr

end LinkStones.Geometry
