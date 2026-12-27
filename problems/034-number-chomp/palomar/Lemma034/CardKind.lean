module

public import Lemma034.CardBalance

@[expose] public section

namespace Chomp.Circuit
open Numbers Series Fan Exchange Box Spikes Actual Fence Garden
variable {S U V A B C D W : Pool} {m N x y i j k p q r n : Nat}
variable {L H I J R : List Nat} {f g w : Nat → Nat}
abbrev Lite (L : List Nat) :=
  L.length%2=1 ∧ ∀ R ∈ ports, meets L R → (left L R).length%2=0

abbrev Pick (L : List Nat) (r : Nat) :=
  ∃ R ∈ ports, meets L R ∧ (left L R).length=1 ∧ hue (left L R)=r

abbrev Deep (L : List Nat) := L.length=3 ∧ Pick L 0 ∧ Pick L 1

theorem Frame.size (h : Frame S C D N f) (l : Valid L) :
    num N (see f L)=L.length :=
  (h.grid.sub l.2).size l.1

theorem Frame.mild (h : Frame S C D N f) (l : Valid L) (e : Lite L) :
    Mild S (see f L) N := by
  refine ⟨(h.size l).symm ▸ e.1,?_⟩
  intro p a
  obtain ⟨R,t,u⟩ := h.exactHit p (liftHit l a)
  rw [u.less l,h.size (l.left_ok _)]
  exact e.2 R t ((u.hit l).mp a)

theorem Frame.tiny (h : Frame S C D N f) (l : Valid L) (e : L.length=1) :
    Mild S (see f L) N := by
  apply mild_one
  · rintro _ ⟨i,a,rfl⟩
    exact h.grid.1 i (l.2 i a)
  obtain ⟨i,rfl⟩ := List.length_eq_one_iff.mp e
  refine ⟨f i,⟨i,.head _,rfl⟩,?_⟩
  rintro _ ⟨j,t,rfl⟩
  exact congrArg f (List.mem_singleton.mp t)

theorem left_short (a : meets L R) : (left L R).length<L.length := by
  unfold left
  apply List.length_filter_lt_length_iff_exists.mpr
  obtain ⟨i,b,c⟩ := a
  exact ⟨i,b,by simp [c]⟩

theorem Frame.rich (h : Frame S C D N f) (b : Balance S N f g w)
    (l : Valid L) (e : Deep L) :
    Rich S (see f L) N := by
  refine ⟨by rw [h.size l,e.1],?_,?_⟩
  · intro p a m
    obtain ⟨R,_,u⟩ := h.exactHit p (liftHit l a)
    rw [u.less l,h.size (l.left_ok _)] at m
    rw [u.less l]
    have := left_short ((u.hit l).mp a)
    have := e.1
    exact h.tiny (l.left_ok R) (by omega)
  intro r a
  have z : Pick L r := by
    rcases (show r=0 ∨ r=1 by omega) with rfl | rfl
    · exact e.2.1
    exact e.2.2
  obtain ⟨R,t,u,o,c⟩ := z
  obtain ⟨p,v⟩ := h.has R t
  refine ⟨p,(v.hit l).mpr u,?_⟩
  rw [v.less l,b.parity (l.left_ok R),c]
  exact ⟨h.tiny (l.left_ok R) o,rfl⟩
end Chomp.Circuit
