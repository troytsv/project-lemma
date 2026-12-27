module

public import Lemma034.CardRepair

@[expose] public section

namespace Chomp.Circuit
open Numbers Series Fan Exchange Box Spikes Actual Fence Garden
variable {S U V A B C D W : Pool} {m N x y i j k p q r n : Nat}
variable {L H I J R : List Nat} {f g w : Nat → Nat}
abbrev priv (R : List Nat) := 9∉R ∧ 10∉R ∧ ∃ i ∈ tags, ∀ j ∈ tags, j∈R ↔ j=i
def miss (R : List Nat) (i : Nat) := if i∈R then 0 else 1
abbrev cap (R : List Nat) :=
  ((left tags R).length+miss R 9+miss R 10)%2=1 ∧
    ∃ I ∈ ports, both I ∧ over (left tags R) I
abbrev ok (R : List Nat) :=
  priv R ∨ cap R ∨ (both R ∧ (cross (left tags R) ∨ joint (left tags R)))

set_option synthInstance.maxSize 10000 in
set_option maxRecDepth 7000 in
set_option maxHeartbeats 900000 in
theorem walls : ∀ R ∈ ports, meets tags R → ok R := by decide

theorem Frame.home (h : Frame S C D N f) (t : trace S C D f p R) (z : priv R) :
    Barrier S (see f tags) C D N p := by
  obtain ⟨a,b,i,r,v⟩ := z
  refine .inl ⟨f i,⟨i,r,rfl⟩,fun j w x => a ((t.2.2.1 j w).mp x),
    fun j w x => b ((t.2.2.2 j w).mp x),?_⟩
  rintro _ ⟨j,u,rfl⟩
  rw [t.2.1 _ u,v _ u]
  exact ⟨congrArg f,h.grid.2 _ u _ r⟩

theorem all_or_none (z : ∀ x, U x → (above S p x ↔ i∈R)) :
    whole S U p (miss R i) := by
  by_cases b : i∈R
  · exact .inl ⟨ite_eq_left b,fun x u => (z x u).mpr b⟩
  exact .inr ⟨ite_eq_right b,fun x u e => b ((z x u).mp e)⟩

theorem Frame.cover (h : Frame S C D N f) (t : trace S C D f p R) (z : cap R) :
    Barrier S (see f tags) C D N p := by
  obtain ⟨a,I,o,u,y⟩ := z
  obtain ⟨q,v⟩ := h.has _ o
  have c := v.central u
  refine .inr (.inl ⟨_,_,all_or_none t.2.2.1,all_or_none t.2.2.2,?_,?_⟩)
  · rw [t.less tag_ok]
    refine ⟨q,v.1,?_⟩
    rintro i (w|w|w)
    · exact v.common (tag_ok.left_ok _) y _ w
    · exact c.1 i w
    exact c.2 i w
  rwa [t.less tag_ok,h.size (tag_ok.left_ok _)]

theorem Frame.wall (h : Frame S C D N f) (b : Balance S N f g w)
    (e : support S (see f tags) p) : Barrier S (see f tags) C D N p := by
  obtain ⟨R,o,t⟩ := h.exactHit _ e
  rcases walls R o ((t.hit tag_ok).mp e) with u|u|⟨u,v⟩
  · exact h.home t u
  · exact h.cover t u
  have c := t.central u
  refine .inr (.inr ⟨c.1,c.2,?_⟩)
  rw [t.less tag_ok]
  exact v.imp (h.crossed (tag_ok.left_ok _)) (h.joint b (tag_ok.left_ok _))
end Chomp.Circuit
