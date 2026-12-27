import DuoPassFifth
import CoastPassEarly
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000


def row (a c z j u b : Nat) : Board := fun t =>
  Physical.Board a c t ∧ t<5*a ∧ t≠4*a+2 ∧ t≠4*a+z ∧ t≠4*a+j ∧
    t≠4*a+u ∧ t≠4*a+b

structure Tests (a c r m : Nat) : Prop where
  zero : ∀ j, m+1≤j → j≤r+1 → Loss a c off (row a c 0 j 2 2)
  one : ∀ j, j=m+1 ∨ j=r+2 → Loss a c off (row a c 1 j 2 2)
  left : ∀ u v, joints m u v → ∀ j, 3≤j → j<a → j≠u → j≠r-1+v →
    Loss a c off (row a c 0 j u (r-1+v))
  right : ∀ u v, joints m u v →
    Loss a c off (row a c 1 (if u=3 then 4 else 3) u (r-1+v))

theorem outer (s : Params a c r m) (h : 10≤m) (g : Tests a c r m) :
    ∀ x, 4*a≤x → x<5*a+1 → active a m x → bare a c x →
    (D a c x (5*a+1) ∨ D a c (outerMove a m x) (5*a+1)) →
    Loss a c off (clip (5*a) (duo a c (bare a c) x (outerMove a m x))) := by
  intro x l t _ p d
  have := s.length; have := s.cm; have := s.away; have := bareRange p
  suffices ∃ z j, (z=0 ∧ m+1≤j ∧ j≤r+1 ∨ z=1 ∧ (j=m+1 ∨ j=r+2)) ∧
      (x=4*a+z ∧ outerMove a m x=4*a+j ∨ x=4*a+j ∧ outerMove a m x=4*a+z) by
    obtain ⟨z,j,w,b⟩ := this
    have k : Loss a c off (row a c z j 2 2) := by
      rcases w with ⟨rfl,p,q⟩|⟨rfl,p⟩
      · exact g.zero j p q
      exact g.one j p
    have eq : clip (5*a) (duo a c (bare a c) x (outerMove a m x)) = row a c z j 2 2 := by
      funext y; apply propext
      unfold clip duo cut bare board nil D row
      by_cases e : Physical.Board a c y <;> simp [e] <;> omega
    rwa [eq]
  unfold D at d
  unfold outerMove at d ⊢
  rw [ite_eq_right (by omega : ¬x≤3*a+m), ite_eq_right (by omega : x≠4*a-1), ite_eq_right (by omega : ¬x<4*a)] at d ⊢
  by_cases z : x=4*a+1 ∨ x=5*a-m+2
  · by_cases v : x=4*a+1
    · refine ⟨1,m+1,by repeat' first | omega | split⟩
    refine ⟨1,r+2,by repeat' first | omega | split⟩
  by_cases u : x=4*a
  · refine ⟨0,m+1,by repeat' first | omega | split⟩
  refine ⟨0,x-4*a,?_⟩
  rw [ite_eq_right (by omega : ¬x≤4*a+1), ite_eq_right (by omega : x≠5*a-m+2),
      ite_eq_left (by omega : x<5*a)] at d ⊢
  repeat' first | omega | split at d | split

theorem inner (s : Params a c r m) (h : 10≤m) (g : Tests a c r m) :
    ∀ u v, joints m u v → ∀ x, 4*a≤x → x<5*a+1 → bandMove a m x → strand a m u v x →
    Loss a c off (clip (5*a) (duo a c (upon a c (strand a m u v)) x (innerMove a m u v x))) := by
  intro u v e x l t b p
  have := s.length; have := s.cm; have := s.away; have := e
  unfold strand at p
  unfold bandMove at b
  unfold joints at this
  by_cases z : x=4*a+1
  · have eq : clip (5*a) (duo a c (upon a c (strand a m u v)) x (innerMove a m u v x)) =
        row a c 1 (if u=3 then 4 else 3) u (r-1+v) := by
      funext y; apply propext
      unfold clip duo cut D upon strand row innerMove
      rw [ite_eq_left z]
      by_cases f : Physical.Board a c y <;> simp [f] <;> (try split) <;> omega
    rw [eq]; exact g.right u v e
  have eq : clip (5*a) (duo a c (upon a c (strand a m u v)) x (innerMove a m u v x)) =
        row a c 0 (x-4*a) u (r-1+v) := by
    funext y; apply propext
    unfold clip duo cut D upon strand row innerMove
    rw [ite_eq_right z,ite_eq_right (by omega : x≠5*a+1),ite_eq_left (by omega : 4*a<x)]
    by_cases f : Physical.Board a c y <;> simp [f] <;> omega
  rw [eq]; exact g.left u v e _ (by omega) (by omega) (by omega) (by omega)

#print axioms outer
#print axioms inner

end
end Screen.DuoPass.FifthHigh
