module

public import Lemma034.CardSplit

@[expose] public section

namespace Chomp.Circuit
open Numbers Series Fan Exchange Box Spikes Actual Fence Garden
variable {S U V A B C D W : Pool} {m N x y i j k p q r n : Nat}
variable {L H I J R : List Nat} {f g w : Nat → Nat}
theorem Frame.twin (h : Frame S C D N f) (b : Balance S N f g w) (l : Valid L)
    (e : pair L r) : Twin S (see f L) N r := by
  refine ⟨_,_,h.separate l,h.independent l,h.subwest l,h.subeast l,divide l e.1,?_,?_⟩
  · exact e.2.1.imp (fun a => ⟨h.mild (l.keep_ok _) a.1,h.mild (l.keep_ok _) a.2⟩)
      (fun a => ⟨h.rich b (l.keep_ok _) a.1,h.rich b (l.keep_ok _) a.2⟩)
  rw [Nat.add_mod,b.parity (l.keep_ok west),b.parity (l.keep_ok east)]
  exact e.2.2.symm

theorem Frame.crossed (h : Frame S C D N f) (l : Valid L) (e : cross L) :
    Mixed S (see f L) N := by
  have u := h.size (l.keep_ok west)
  have v := h.size (l.keep_ok east)
  have := e.2
  by_cases a : (keep L west).length%2=1
  · exact ⟨_,_,h.separate l,h.independent l,h.subwest l,h.subeast l,divide l e.1,
      by omega,by omega⟩
  exact ⟨_,_,(h.separate l).symm,(h.independent l).symm,h.subeast l,h.subwest l,
    fun _ => (divide l e.1 _).trans or_comm,by omega,by omega⟩

abbrev joint (L : List Nat) := 0∈L ∧
  (pair (left L [0]) 0 ∨ pair (left L [0]) 1)

theorem Frame.joint (h : Frame S C D N f) (b : Balance S N f g w) (l : Valid L)
    (e : joint L) : Adjust S (see f L) N := by
  obtain ⟨p,t⟩ := h.has [0] (by decide)
  have c : ∀ i, see f L i → (above S p i ↔ i=f 0) := by
    rintro _ ⟨i,u,rfl⟩
    rw [t.2.1 i (l.2 i u),List.mem_singleton]
    exact ⟨congrArg f,h.grid.2 _ (l.2 i u) _ (by decide)⟩
  have a : ∃ r, pair (left L [0]) r :=
    e.2.elim (fun z => ⟨0,z⟩) (fun z => ⟨1,z⟩)
  obtain ⟨r,z⟩ := a
  refine ⟨_,_,r,⟨_,e.1,rfl⟩,t.1,c,?_⟩
  rw [h.taken l (by decide)]
  exact h.twin b (l.left_ok _) z
end Chomp.Circuit
