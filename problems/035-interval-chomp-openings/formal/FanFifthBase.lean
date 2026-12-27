import DuoPassFifth
namespace Screen.DuoPass.FanFifth
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

def ext (a c m u v x : Nat) :=
  clip (5*a) (cut a c (upon a c (strand a m u v)) x)
def Outer (a c m : Nat) := ∀ x, active a m x → bare a c x →
    (D a c x (5*a+1) ∨ D a c (outerMove a m x) (5*a+1)) →
    Loss a c off (clip (5*a) (duo a c (bare a c) x (outerMove a m x)))
def Inner (a c m : Nat) := ∀ u v, joints m u v → ∀ x, bandMove a m x → strand a m u v x →
    Loss a c off (clip (5*a) (duo a c (upon a c (strand a m u v)) x (innerMove a m u v x)))

theorem occupied (s : Params a c r m) (e : strand a m u v y) (b : 2*a≤y)
    (l : y<5*a) (d : ¬D a c x y) : ext a c m u v x y := by
  refine ⟨⟨⟨e,?_⟩,d⟩,l⟩
  rw [show y=2*a+(y-2*a) by omega]
  exact fullAfter (complete s) (by omega) _

theorem atZero (s : Params a c r m) (_h : 10≤m) (f : Inner a c m) (e : joints m u v) :
    ¬Loss a c off (ext a c m u v (4*a)) := by
  have := s.length;have := s.away;have := s.cm
  have b := e;unfold joints at b
  let y := 4*a+(if u=3 then 4 else 3)
  have ly : 4*a+3≤y ∧ y≤4*a+4 ∧ y≠4*a+u := by unfold y;split <;> omega
  have p : strand a m u v y := by unfold strand;omega
  have w := f u v e y (.inr (by omega)) p
  have r : innerMove a m u v y=4*a := by
    unfold innerMove
    repeat' split
    all_goals omega
  rw [r,Layers.swap] at w
  have eq : cut a c (ext a c m u v (4*a)) y =
      clip (5*a) (duo a c (upon a c (strand a m u v)) (4*a) y) := by
    funext z;apply propext
    unfold ext clip duo cut
    exact and_assoc.trans ((and_congr_right fun _ => and_comm).trans and_assoc.symm)
  exact fun z => (recursion.mp z).2 ⟨_,occupied s p (by omega) (by omega) (by unfold D;omega),
    by rwa [eq]⟩

theorem lastPair (s : Params a c r m) (_h : 10≤m) (f : Outer a c m) :
    ¬Loss a c off (ext a c m m m (4*a-1)) := by
  have := s.length;have := s.away;have := s.cm
  have p : bare a c (4*a-1) := by
    refine .inl ⟨by omega,?_,by omega,by omega⟩
    rw [show 4*a-1=2*a+(4*a-1-2*a) by omega]
    exact fullAfter (complete s) (by omega) _
  have w := f _ (.inr (by omega)) p (.inl (by unfold D;omega))
  have r : outerMove a m (4*a-1)=3*a+1 := by
    unfold outerMove
    repeat' split
    all_goals omega
  rw [r] at w
  have eq : cut a c (ext a c m m m (4*a-1)) (3*a+1) =
      clip (5*a) (duo a c (bare a c) (4*a-1) (3*a+1)) := by
    funext z;apply propext
    unfold ext clip duo cut strand upon bare board nil D
    by_cases b : Physical.Board a c z <;> simp [b] <;> omega
  exact fun z => (recursion.mp z).2 ⟨3*a+1,occupied s (by unfold strand;omega)
    (by omega) (by omega) (by unfold D;omega),by rwa [eq]⟩
#print axioms atZero
#print axioms lastPair
end
end Screen.DuoPass.FanFifth
