import EvenRayClose
import QuietLengths
namespace Layers.Ray
open Interval
noncomputable section
variable {a c r m i j k x y z l h p q u v d t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

/-- Freeze the first two levels. An even bottom move in (m,r] leaves
    exactly one window of the top row. -/
def Floor (a : Nat) (P : Board) := ∀ z, z<2*a → P z
def Check (m r x : Nat) := m<x ∧ x≤r ∧ x%2=0
def window (a m x : Nat) (P : Board) := pop P (2*a+x-m) (2*a+x)

theorem Floor.stay (g : Floor a P) (c) (e : 2*a≤z) : Floor a (cut a c P z) :=
  fun _ u => ⟨g _ u,by unfold D; omega⟩

theorem stackWin (s : Size a c r m) (g : Floor a P) (d : Check m r x) (e : window a m x P%2=0) :
    goodAt a c off P x := by
  have := s.am; have := s.mc; have := s.m3; have := s.rm; have := s.od; have := s.ev
  rcases d with ⟨_,_,_⟩
  let W := cut a c P x
  have bot' (z) (t : z<a) : W z ↔ z≠x := by
    unfold W cut D; rw [and_iff_right (g z (by omega))]; omega
  have bots := botOne (by omega) bot'
  have bs : pop W a (a+a)=a+x-a := by
    apply band (by omega) (by omega)
    intro z _ t; unfold W cut D; rw [and_iff_right (g z (by omega))]; omega
  have cs : pop W (2*a) (2*a+a)=window a m x P := by
    unfold window
    rw [add W (j:=2*a+x-m) (by omega) (by omega),add W (l:=2*a+x-m) (r:=2*a+a) (j:=2*a+x) (by omega) (by omega),
      pop0 (P:=W) (l:=2*a) (r:=2*a+x-m) (by rintro z h u ⟨_,f⟩; unfold D at f; omega),
      pop0 (P:=W) (l:=2*a+x) (r:=2*a+a) (by rintro z h u ⟨_,f⟩; unfold D at f; omega),
      Nat.add_zero,Nat.zero_add]
    exact popEq (fun z l t => and_iff_left (by unfold D; omega))
  unfold bot at bots
  refine ⟨g _ (by omega),stack (P:=W) s (by rw [Nat.zero_add]; omega) (by omega) (by omega) ?_ ?_ ?_⟩
  · rintro z ⟨_,v⟩; unfold D at v; omega
  · exact (bot' 0 (by omega)).mpr (by omega)
  exact fun _ _ _ => ⟨g _ (by omega),by unfold D; omega⟩

theorem inWindow (s : Size a c r m) (g : Floor a P) (d : Check m r x) (e : window a m x P%2=1)
    (l : 2*a+x-m≤z) (u : z<2*a+x) (t : P z) : Twin a c P x z := by
  have := s.am; have := s.mc; have := s.m3; have := s.rm
  have nx := d.1; have := d.2.1
  have v : window a m x (cut a c P z)+1=window a m x P :=
    popDrop l u t (fun _ _ _ => and_congr_right (fun _ => by unfold D; omega))
  have h := stackWin s (g.stay c (by omega : 2*a≤z)) d (by omega)
  have eq : duo a c P z x=duo a c P x z := by
    funext y; apply propext; unfold duo cut; exact and_right_comm
  exact ⟨h.1.1,t,by unfold D; omega,h.1.2,eq ▸ show Loss a c off (duo a c P z x) from h.2⟩

theorem checkMove (s : Size a c r m) (g : Floor a P) (d : Check m r x) :
    goodAt a c off P x ↔ window a m x P%2=0 := by
  refine ⟨fun w => ?_,stackWin s g d⟩
  by_cases h : window a m x P%2=0
  · exact h
  obtain ⟨z,l,u,t⟩ := popPoint (show pop P (2*a+x-m) (2*a+x)≠0 by unfold window at h; omega)
  exact False.elim ((inWindow s g d (by omega) l u t).left.block w)

end
end Layers.Ray
