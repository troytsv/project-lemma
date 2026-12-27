import FanFifthSides
namespace Screen.DuoPass.FanFifth
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

set_option maxHeartbeats 1200000
theorem ending (s : Params a c r m) (h : 10≤m) (e : joints m u 4) (p : m-3≤u)
    (g : EndLaw a c (a-c) m) : ¬Loss a c off (ext a c m u 4 (4*a-1)) := by
  have := s.length;have := s.cm;have := s.away
  have b:=e;unfold joints at b
  obtain ⟨j,t,d,z⟩:∃ j t, (j=m-3 ∨ j=m-1) ∧ (u=j ∧ t=j+1 ∨ u=j+1 ∧ t=j) := by
    refine ⟨if u≤m-2 then m-3 else m-1,if u=m-3 ∨ u=m-1 then u+1 else u-1,?_⟩
    repeat' first | split | omega
  have v:ext a c m u 4 (4*a-1) (4*a+t):=
    occupied s (by unfold strand;omega) (by omega) (by omega) (by unfold D;omega)
  intro f;apply (recursion.mp f).2
  refine ⟨_,v,g _ _ d (room s h e (by omega) (by omega)) ?_ ?_⟩
  all_goals
    intros
    unfold ext clip cut D upon strand
    have enter (z) (d:2*a≤z) : Physical.Board a c z := by
      rw [show z=2*a+(z-2*a) by omega]; exact fullAfter (complete s) (by omega) _
  · rename_i l _
    simp only [enter _ (by omega : 2*a≤3*a+l),and_true];omega
  rename_i l
  simp only [enter _ (by omega : 2*a≤4*a+l),and_true];omega

theorem exits (s : Params a c r m) (h : 10≤m) (w : 3*m≤r)
    (f : Outer a c m) (g : Inner a c m) (left : SideLaw a c (a-c) m) (right : EndLaw a c (a-c) m) :
    ∀ u v, joints m u v → ∀ x, 4*a-m≤x → x≤4*a →
      ¬Loss a c off (clip (5*a) (cut a c (upon a c (strand a m u v)) x)) := by
  intro u v e x l b
  by_cases a₀:x=4*a
  · subst x;exact atZero s h g e
  by_cases t:x<4*a-1
  · exact before s h e l t
  obtain rfl:x=4*a-1:=by omega
  have p:=e;unfold joints at p
  by_cases q:v=4
  · subst v
    by_cases y:m-3≤u
    · exact ending s h e y right
    exact start (i:=m-3) s h w e (.inr (by omega)) left
  have eq:u=m:=by omega
  subst u
  by_cases d:v=m
  · subst v;exact lastPair s h f
  exact start (i:=4) s h w e (.inl (by omega)) left

#print axioms exits
end
end Screen.DuoPass.FanFifth
