import NearLineMiddlePassShiftTop
namespace NearPass.Origin
open Interval NearRim Hall
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem neutral (s : Size a c) (f : AtZero a c P) (u : above a P%2=0)
    (v : Peak a c h P) (w : F a c P=1)
    (l : 0<i) (r : i<a) (n : i≤h ∨ k a c+h<i) (p : P (a+i))
    (e : ¬Signal a c (cut a c P (a+i))) : Shift a c P := by
  have := s.width;have := s.offset;have := v.top
  apply shift s f u l r p
  right
  refine ⟨?_,e⟩
  have eq : F a c (cut a c P (a+i))=F a c P := by
    apply popEq
    intro z j t
    refine ⟨fun q => q.1,?_⟩
    intro q
    have y : z=2*a+k a c+h := by
      by_cases ne : z=2*a+k a c+h
      · exact ne
      have a' : F a c (cut a c P z)+1=F a c P := dPop (by omega) j t q
      have a'' : F a c (cut a c P z)=0 := by omega
      exact False.elim (popVoid a'' (by omega) (by unfold k; omega)
        (survives v.point (by omega) (by omega)))
    rw [bMove s (by omega) (by omega) (by omega) t]
    exact ⟨q,by omega⟩
  omega

theorem countNeutral (s : Size a c) (f : AtZero a c P) (u : above a P%2=0)
    (v : Peak a c h P) :
    (pop P (a+1) (a+h+1)+pop P (a+k a c+h+1) (2*a))%2=1 := by
  have := s.width;have := s.offset;have := s.odd;have := s.even;have := v.top
  have j : c-1<k a c := by unfold k;omega
  have t : k a c+h<a := by unfold k;omega
  have cnt : pop P a (a+1)=1 := popSingle (by omega) (by omega) f.zero (by intros; omega)
  have cnt' : pop P (a+h+1) (a+k a c+h+1)=k a c := by
    rw [popfull]
    · omega
    intro z l r
    rw [show z=a+(z-a) by omega]
    exact v.force s f (by omega) (by omega)
  unfold above at u
  rw [Gap.add _ (j:=a+1) (by omega) (by omega),cnt,
      Gap.add _ (l:=a+1) (j:=a+h+1) (by omega) (by omega),
      Gap.add _ (l:=a+h+1) (j:=a+k a c+h+1) (by omega) (by omega),cnt'] at u
  unfold k at *;omega

theorem smallOne (s : Size a c) (f : AtZero a c P) (u : above a P%2=0)
    (v : Peak a c h P) (w : F a c P=1)
    (m : FirstB a P b) (r : b≤c-1) (o : b%2=0) :
    Shift a c P := by
  have := s.width;have := s.offset; have := v.top
  by_cases n : ∃ i, 0<i ∧ i<a ∧ (i≤h ∨ k a c+h<i) ∧ i≠b ∧ P (a+i)
  · obtain ⟨i,j,t,d,y,p⟩ := n
    apply neutral s f u v w j t d p
    rintro ⟨i',_,_,_,m',o',_⟩
    have := unique m' (carry s m y r)
    omega
  have le : b≤h := by
    by_cases d : b≤h
    · exact d
    have j : b≤k a c+h := by unfold k;omega
    have cnt := countNeutral s f u v
    rw [pop0 (l:=a+1) (by intro z l t p; exact n ⟨z-a,by omega,by omega,.inl (by omega),by omega,
                             by rwa [show a+(z-a)=z by omega]⟩),
        pop0 (by intro z l t p; exact n ⟨z-a,by omega,by omega,.inr (by omega),by omega,
                   by rwa [show a+(z-a)=z by omega]⟩)] at cnt
    omega
  apply neutral s f u v w m.1 (by omega) (.inl le) m.2.1
  rintro ⟨i,x,_,l,⟨j,p,_⟩,_,_,q⟩
  have ne : i≠b := fun e => p.2 (.inl (by omega))
  have hi : h<i := Nat.lt_of_not_ge (fun g => n ⟨i,j,by omega,.inl g,ne,p.1⟩)
  have cnt : H a c (cut a c P (a+b)) x=0 := pop0 (by
    intro z g t y
    exact n ⟨z-a,by omega,by omega,.inr (by omega),by omega,
      by rw [show a+(z-a)=z by omega];exact y.1⟩)
  omega

end
end NearPass.Origin
