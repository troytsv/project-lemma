import Deck

namespace Rim
open Interval
noncomputable section
variable {a c x : Nat} {P : Board}

theorem bit01 (P : Board) (x : Nat) : bit P x=0 ∨ bit P x=1 := by
  have := proper P x; omega

theorem Floor.mask (s : Size a c) (d : Floor a c P) :
    back a P=7+8*bit P a+16*bit P (a+1)+32*toe a P := by
  obtain ⟨u,v,w⟩ := d.edge3 s
  unfold back toe
  rw [bit1 u,bit1 v,bit1 w]

theorem Floor.quiet (s : Size a c) (d : Floor a c P) : Five.small (front P) (back a P) := by
  rw [(front7 P).mpr d.three,d.mask s]
  unfold toe
  rcases bit01 P a with h|h <;> rcases bit01 P (a+1) with g|g <;>
    rcases bit01 P (a+2) with v|v <;> rw [h,g,v] <;> decide

theorem lostBit (h : D a c x (a+2)) : bit (cut a c P x) (a+2)=0 :=
  bit0 (fun p => p.2 h)

theorem pin0 (s : Size a c) (d : Floor a c P) :
    ¬Five.small (front (cut a c P 0)) (back a (cut a c P 0)) := by
  have := s.width; have := s.offset
  obtain ⟨u,v,w⟩ := d.edge3 s
  obtain ⟨_,l,r⟩ := d.three
  unfold front back
  rw [bits (by omega),bits (by omega),bits (by omega),bits (by omega),
      bits (by omega),bits (by omega),
      bit0 (show ¬cut a c P 0 a from fun m => m.2 (by unfold D; omega)),
      bit0 (show ¬cut a c P 0 (a+1) from fun m => m.2 (by unfold D; omega)),
      lostBit (by unfold D; omega),bit1 l,bit1 r,bit1 u,bit1 v,bit1 w,
      ite_eq_right (show a-3≠0 by omega),ite_eq_right (show a-2≠0 by omega),
      ite_eq_right (show a-1≠0 by omega),ite_eq_left rfl]
  decide

theorem pin1 (s : Size a c) (d : Floor a c P) :
    front (cut a c P 1)=5 ∧ back a (cut a c P 1)=7+8*bit P a := by
  have := s.width; have := s.offset
  obtain ⟨u,v,w⟩ := d.edge3 s
  obtain ⟨i,_,k⟩ := d.three
  constructor
  · exact (front5 _).mpr ⟨survives i (by decide) (by omega),fun t => t.2 (.inl rfl),
      survives k (by decide) (by omega)⟩
  unfold back
  rw [bits (by omega),bits (by omega),bits (by omega),bits (by omega),
      bit0 (show ¬cut a c P 1 (a+1) from fun m => m.2 (by unfold D; omega)),
      lostBit (by unfold D; omega),bit1 u,bit1 v,bit1 w]
  repeat' first | split | omega

theorem pin2 (s : Size a c) (d : Floor a c P) :
    front (cut a c P 2)=3 ∧ back a (cut a c P 2)=7+8*bit P a+16*bit P (a+1) := by
  have := s.width; have := s.offset
  obtain ⟨u,v,w⟩ := d.edge3 s
  obtain ⟨i,j,_⟩ := d.three
  constructor
  · exact (front3 _).mpr ⟨survives i (by decide) (by omega),
      survives j (by decide) (by omega),fun t => t.2 (.inl rfl)⟩
  unfold back
  rw [bits (by omega),bits (by omega),bits (by omega),bits (by omega),bits (by omega),
      lostBit (by unfold D; omega),bit1 u,bit1 v,bit1 w]
  repeat' first | split | omega

theorem pinXY (s : Size a c) (d : Floor a c P) (hx : x=1 ∨ x=2)
    (h : Five.small (front (cut a c P x)) (back a (cut a c P x))) :
    (front (cut a c P x)=5 ∧ back a (cut a c P x)=15 ∧ bit P a=1) ∨
    (front (cut a c P x)=3 ∧ (back a (cut a c P x)=15 ∨ back a (cut a c P x)=23) ∧
     edge a P=1) := by
  rcases hx with rfl|rfl
  · obtain ⟨f,q⟩ := pin1 s d
    rw [f,q] at h
    left; refine ⟨f,?_⟩
    rcases bit01 P a with k|k
    · rw [k] at h; exact False.elim ((by decide : ¬Five.small 5 (7+8*0)) h)
    rw [q,k]; decide
  obtain ⟨f,q⟩ := pin2 s d
  right; refine ⟨f,?_⟩
  rw [f,q] at h
  rw [q]; unfold edge
  rcases bit01 P a with k|k <;> rcases bit01 P (a+1) with j|j <;>
    rw [k,j] at h ⊢ <;> first | decide | exact False.elim ((by decide : ¬Five.small _ _) h)

theorem pinQ (s : Size a c) (d : Floor a c P) (l : a-3≤x) (r : x<a)
    (ne : toe a P=1 ∨ edge a P=0) :
    ¬Five.small (front (cut a c P x)) (back a (cut a c P x)) := by
  have := s.width; have := s.offset
  let j := x-(a-3)
  have hn : j<3 := by unfold j; omega
  have eq : a-3+j=x := by unfold j; omega
  have v := eraseOne s j (by omega) (P:=P)
    (d.pinOK _ (.inr ⟨by omega,by omega⟩))
  rw [eq] at v
  rw [frontEq s (by omega),(front7 P).mpr d.three,v,d.mask s]
  unfold toe edge at ne
  unfold toe
  have z : j=0 ∨ j=1 ∨ j=2 := by omega
  rcases bit01 P a with k|k <;> rcases bit01 P (a+1) with g|g <;>
    rcases bit01 P (a+2) with t|t <;> rw [k,g,t] <;>
    first | omega | (rcases z with e|e|e <;> rw [e] <;> decide)

end
end Rim
