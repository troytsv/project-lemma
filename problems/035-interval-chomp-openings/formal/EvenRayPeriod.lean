import EvenRaySmall
namespace Layers.Ray
open Interval
noncomputable section
variable {a c r m i j k x y z l h p q u v d t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

open Blocks

theorem lengths (s : Size a c r m) (n : Nat) :
    Loss a c off (seg n) ↔ n%(2*a+r)<a ∧ n%(2*a+r)%2=0 := by
  have := s.rm
  exact (Blocks.lengths (quiet s) n).trans (before s (Nat.mod_lt _ (by omega))).1

theorem periods (s : Size a c r m) (p : Nat) :
    (∀ n, Loss a c off (seg (p+n)) ↔ Loss a c off (seg n)) ↔ 2*a+r ∣ p := by
  have := s.rm; have := s.m3; have := s.am; have := s.od; have := s.ev
  have l : 0<2*a+r := by omega
  constructor
  · intro w
    apply Nat.dvd_of_mod_eq_zero
    have e := (w 0).mpr ((before s (by omega : 0<2*a+r)).1.mpr (by omega))
    rw [Nat.add_zero,lengths s] at e
    have v := (w (a-1)).mpr ((before s (by omega : a-1<2*a+r)).1.mpr (by omega))
    rw [lengths s,←Nat.mod_add_mod, Nat.mod_eq_of_lt
      (by omega : p%(2*a+r)+(a-1)<2*a+r)] at v
    omega
  intro h n
  rw [lengths s,lengths s,Nat.add_mod,Nat.mod_eq_zero_of_dvd h,Nat.zero_add,Nat.mod_mod]

theorem silent (s : Size a c r m) (p : Nat) : Silent a c allPts p ↔ 2*a+r ∣ p := by
  constructor
  · intro g; exact (periods s p).mp (segment g)
  intro v; rw [divide (quiet s),Nat.mod_eq_zero_of_dvd v]
  intro P g x l; omega

theorem moves (s : Size a c r m) (n x : Nat) :
    goodAt a c off (seg n) x ↔ ∃ i, x=n-n%(2*a+r)+i ∧ menu a r m (n%(2*a+r)) i := by
  have := s.rm
  have d : n-n%(2*a+r)+n%(2*a+r)=n := Nat.sub_add_cancel (Nat.mod_le ..)
  have b : 2*a+r ∣ n-n%(2*a+r) := by
    refine ⟨n/(2*a+r),?_⟩; have := Nat.mod_add_div n (2*a+r);omega
  have front : Front a c allPts (n-n%(2*a+r)) (seg n) := by
    refine ⟨fun _ _ => trivial,fun _ _ _ => by unfold seg; omega,?_⟩
    intro y h j _ g; unfold D at g; unfold seg at h ⊢; omega
  have q : slide (n-n%(2*a+r)) allPts (seg n)=seg (n%(2*a+r)) := by
    funext j; apply propext; unfold slide allPts seg; rw [true_and]; omega
  rw [((silent s _).mpr b).gate.moves front (fun v => v),q]
  exact exists_congr (fun _ => and_congr_right (fun _ =>
    (before s (Nat.mod_lt _ (by omega))).2 _))

#print axioms lengths
#print axioms silent
#print axioms moves

end
end Layers.Ray
