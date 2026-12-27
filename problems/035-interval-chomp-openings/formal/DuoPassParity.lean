import DuoPassCarry
import DuoPassLower
namespace Screen.DuoPass
open Interval Layers
noncomputable section
variable {a c r m i b j x y : Nat} {P Q W : Board}

open Current.Wide.Arch
set_option maxHeartbeats 1500000

def bare (a c : Nat) : Board := board a c 2 2 1 2 nil nil

def bareMove (a m x : Nat) :=
  if x=4*a-1 then 3*a+1
  else if x<4*a then 3*a+m
  else if x=5*a+1 then 3*a+3
  else if x=5*a-m+2 then 4*a+1
  else if x=4*a+m+1 then 4*a+m+2
  else 4*a+m+1

/-- Only the fixed base without any Z points needs to be tested. -/
structure BareChecks (a c m : Nat) : Prop where
  q : ∀ j, 1≤j → j≤m → ¬Loss a c off (cut a c (bare a c) (3*a+j))
  turns : ∀ x, 4*a-m≤x → bare a c x → Loss a c off (duo a c (bare a c) x (bareMove a m x))

theorem extendBoard (s : Params a c r m) (h : 10≤m)
    (w : inside (6*a+2-m) (6*a) W) : hold a c (augment (bare a c) W) := by
  have := s.length; have := s.away; have := s.cm
  unfold hold Front augment bare board nil
  refine ⟨?_,?_,?_⟩
  · intro x p
    rcases p with (g|g|g)|g
    · exact g.2.1
    · rw [show x=2*a+(x-2*a) by omega]; exact fullAfter (complete s) (by omega) _
    · simp at g
    have := w _ g
    rw [show x=2*a+(x-2*a) by omega]; exact fullAfter (complete s) (by omega) _
  · intro x l k; exact .inl (.inl ⟨by omega,k,by omega,by omega⟩)
  intro y p x k d
  by_cases z : x=y
  · rwa [z]
  unfold D at d
  rcases p with (g|g|g)|g
  · exact .inl (.inl ⟨by omega,k,by omega,by omega⟩)
  · exact .inl (.inl ⟨by omega,k,by omega,by omega⟩)
  · simp at g
  have := w _ g
  exact .inl (.inl ⟨by omega,k,by omega,by omega⟩)

theorem bareStep (s : Params a c r m) (h : 10≤m) (u : 4*a-m≤x) (p : bare a c x) :
    cut a c (bare a c) x (bareMove a m x) ∧
    ∀ z, 6*a+2-m≤z → z<6*a → D a c x z ∨ D a c (bareMove a m x) z := by
  have := s.cm; have := s.length; have := s.away
  have t : (x<5*a ∧ x≠4*a+2) ∨ x=5*a+1 := by
    unfold bare board nil at p; simp at p; omega
  have b : 2*a≤bareMove a m x ∧ bareMove a m x<5*a ∧ bareMove a m x≠4*a+2 ∧
      ¬D a c x (bareMove a m x) := by
    unfold bareMove D; repeat' split
    all_goals omega
  refine ⟨⟨.inl ⟨b.2.1,?_,b.2.2.1,b.2.2.1⟩,b.2.2.2⟩,?_⟩
  · rw [show bareMove a m x=2*a+(bareMove a m x-2*a) by have := b.1; omega]
    exact fullAfter (complete s) (by omega) _
  intro z k l
  unfold bareMove D; repeat' split
  all_goals omega

theorem parity (s : Params a c r m) (h : 10≤m) (g : BareChecks a c m)
    (w : inside (6*a+2-m) (6*a) W) (e : pop W (6*a+2-m) (6*a)%2=0) :
    Loss a c off (board a c 2 2 1 2 W nil) := by
  have := s.cm; have := s.length; have := s.away; have := s.even; have := s.em
  have size : Size a c (a-c) m := ⟨by omega,by omega,by omega,by omega,by omega⟩
  have lo : ∀ x, bare a c x → x<6*a+2-m := by
    intro x p; unfold bare board nil at p; simp at p; omega
  have f : board a c 2 2 1 2 W nil=augment (bare a c) W := by
    funext x; apply propext; simp only [board,nil,augment,bare,or_false,or_assoc]
  rw [f]
  apply carry lo (by omega) w e _ (by omega)
  intro V v _ x p
  have q := frontRoom size.region (by omega) (extendBoard s h v)
  by_cases l : x≤3*a
  · exact fun z => CoastPass.initial size s.em q (by omega) l ⟨.inl p,z⟩
  by_cases b : x≤3*a+m
  · have y : cut a c (augment (bare a c) V) x=cut a c (bare a c) x := by
      funext z; apply propext
      refine ⟨?_,fun k => ⟨.inl k.1,k.2⟩⟩
      rintro ⟨j,d⟩
      rcases j with k|k
      · exact ⟨k,d⟩
      have := v _ k; unfold D at d; omega
    rw [y]
    have k := g.q (x-3*a) (by omega) (by omega)
    rwa [show 3*a+(x-3*a)=x by omega] at k
  by_cases t : 4*a-m≤x
  · have z := bareStep s h t p
    exact clearing v z.2 z.1 (g.turns _ t p)
  have o := CoastPass.center size s.em q (by omega) (j:=x-3*a) (by omega) (by omega)
  rw [show 3*a+(x-3*a)=x by omega] at o
  exact fun z => o.reject ⟨.inl p,z⟩

#print axioms parity

end
end Screen.DuoPass

