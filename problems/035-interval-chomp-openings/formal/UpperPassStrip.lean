import UpperPassLast
namespace UpperPass
open Interval Rim Rim.Fans
noncomputable section
variable {a c k m x y z i j l r e t u v : Nat} {P Q : Board}

def window (a m e : Nat) (P : Board) := pop P (3*a+e-m) (3*a+e)

theorem Fresh.protect (s : Fresh a c k m P) (f : Pass a c) (l : Range k m e)
    (v : window a m e P%2=0) : Lose a c (cut a c P (a+e)) := by
  have := s.s.arith
  have u := s.hole (s.wholeB _ (by omega) (by omega)) l
  obtain ⟨_,_,_⟩ := l
  apply Shield.main f u ⟨s.wholeB _ (by omega) (by omega),by unfold D; omega⟩
    (s.high.cut s.s (by omega) (.inl (by omega)))
  · have d := Bdrop (a:=a) (c:=c) (show a≤a+e by omega) (show a+e<2*a-1 by omega)
      (s.wholeB _ (by omega) (by omega))
    unfold Bcount at *
    rw [popfull (P:=P) (fun t l r => s.wholeB _ l (by omega))] at d
    omega
  unfold rowD
  rw [popAdd _ (j:=3*a+e) (by omega) (by omega),pop0 (l:=3*a+e) (by
    intro t l r p; apply p.2; unfold D; omega),Nat.add_zero,
    popAdd _ (j:=3*a+e-m) (by omega) (by omega),pop0 (l:=3*a) (by
    intro t l r p; apply p.2; unfold D; omega),Nat.zero_add]
  rw [popEq (Q:=P) (by intro t l r; exact and_iff_left (by unfold D; omega))]
  exact v

theorem Input.noB (s : Input a c k m P) (f : Pass a c) (l : Range k m e) :
    Win a c (cut a c P (a+e)) := by
  have := s.s.arith
  obtain ⟨_,_,_⟩ := ‹Range k m e›
  let x := 3*a+e-m
  have t : 3*a≤x ∧ 3*a+k+3≤x+2*m ∧ x<3*a+k-2 ∧ x<3*a+e := by unfold x; omega
  have q := s.strip x t.2.1 t.2.2.1
  apply Play.pick (x:=x) ⟨q,by unfold D x; omega⟩
  change Lose a c (duo a c P (a+e) x)
  rw [swapped]
  apply (s.late (x:=x) (by omega)).protect f ⟨by omega,by omega,by omega⟩
  unfold window
  have d := dPop (a:=a) (c:=c) (show 3*a+e≤x+a by omega) (Nat.le_refl x) t.2.2.2 q
  rw [popfull (P:=P) (by intro t l r; exact s.strip _ (by omega) (by omega))] at d
  unfold x at d ⊢
  omega

theorem Input.breach (s : Input a c k m P) (f : Pass a c)
    (l : 3*a+k+3≤x+2*m) (r : x<3*a+k-2) :
    ∃ t, t<2*a+k+1 ∧ goodAt a c (fan a) (cut a c P x) t := by
  have := s.s.arith
  let j := x-3*a
  let e := max (k+3-m) (j+2-j%2)
  have u : Range k m e ∧ 3*a+e-m≤x ∧ x<3*a+e := by unfold Range e j; omega
  have p := s.strip x l r
  have h := s.late (x:=x) (by omega)
  obtain ⟨d,b,v⟩ := u
  have := d.1
  have := d.2.1
  refine ⟨a+e,by omega,h.wholeB _ (by omega) (by omega),h.protect f d ?_⟩
  have y := dPop (a:=a) (c:=c) (by omega) b v p
  rw [popfull (P:=P) (by intro t l r; exact s.strip _ (by omega) (by omega))] at y
  unfold window; omega

#print axioms Fresh.protect
#print axioms Input.breach

end
end UpperPass
