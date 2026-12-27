import NearLineMiddlePassRow
namespace NearPass
open Interval NearRim
noncomputable section
variable {a c x i b v : Nat} {P : Board}


theorem oddU (s : Size a c) (h : Frame a c P) (u : x<c-1)
    (w : goodAt a c off P x) : U a P x%2=1 := by
  have := s.width;have := s.offset
  have j : k a c<a := by unfold k;omega
  obtain ⟨p,g,m,t⟩ := truncation s h u (Nat.le_refl _) j
  by_cases e : U a P x%2=1
  · exact e
  apply False.elim
  apply (recursion.mp w.2).2
  refine ⟨_,p,(fanRule s _ _ (noUpperAfter s h u (Nat.le_refl _) j)).mpr (.inl ⟨g,
    by rw [m];omega,?_⟩)⟩
  rw [t,pop0 (by intro z l r;omega)]

theorem forcedB (s : Size a c) (h : Frame a c P) (u : x<c-1)
    (t : T a P x≠0) : P a ∧ 0<x := by
  have := s.width;have := s.offset
  obtain ⟨z,l,v,p⟩ := popPoint t
  exact ⟨h.field.2.2 _ p _ (.inr (by omega)) (by unfold D;omega),by omega⟩

def onlyLast (a c x : Nat) (P : Board) :=
  ∀ z, a+k a c+x≤z → z<2*a → P z → z=2*a-1

theorem forced (s : Size a c) (h : Frame a c P) (u : x<c-1)
    (t : T a P x≠0) (w : goodAt a c off P x) : onlyLast a c x P := by
  have := s.width;have := s.offset
  obtain ⟨v,x₀⟩ := forcedB s h u t
  intro z l r p
  by_cases e : z=2*a-1
  · exact e
  have non : H a c P x≠0 := by
    intro q
    have j := monoPop (l:=a+k a c+x) P (show z+1≤2*a by omega)
    rw [pop,ite_eq_left l,bit1 p] at j
    unfold H at q;omega
  obtain ⟨m,d,g,y,j⟩ := popMin non
  have m₀ : m≤z := Nat.le_of_not_lt (fun e=>j z l e p)
  let i := m+1-a
  have i₀ : k a c≤i := by unfold i;omega
  have i₁ : i<a := by unfold i;omega
  obtain ⟨q,n,b,r'⟩ := truncation s h u i₀ i₁
  have t : H a c (duo a c P x i) x=1 := by
    rw [r']
    apply popSingle d (by unfold i;omega) y
    intro z l u p
    unfold i at u
    exact Classical.byContradiction fun e=>j z l (by omega) p
  have ma : MinB a (duo a c P x i) 0 := by
    refine ⟨?_,fun j r=>by omega⟩
    unfold k at i₀
    exact survives ((survivesB s u (by omega : a≤a) (by omega)).mpr v) (by omega) (by omega)
  exact False.elim ((recursion.mp w.2).2 ⟨_,q,(fanRule s _ _ (noUpperAfter s h u i₀ i₁)).mpr
    (.inr ⟨by rw [b,oddU s h u w],by rw [t],0,x₀,ma,n⟩)⟩)

theorem towerFrame (s : Size a c) (h : Frame a c P) (u : x<c-1)
    (l : onlyLast a c x P) : Tower a c (cut a c P x) := by
  refine ⟨h.field.cutAt (Nat.zero_le _),?_⟩
  intro z p
  rcases rowShape s u p with t|t|t
  · exact .inl (by omega)
  · exact .inr (.inl (l z t.1 t.2 p.1))
  exact .inr (.inr (by omega))

theorem countBC (s : Size a c) (u : x<c-1) (P : Board) :
    lowB a c (cut a c P x)=U a P x ∧ lowC a c (cut a c P x)=T a P x := by
  have := s.width;have := s.offset
  unfold lowB lowC U T
  rw [Gap.add _ (l:=a) (j:=a+x) (by omega) (by omega),pop0 (l:=a+x)
    (by intro z l r p;apply p.2;unfold D;omega),
    Gap.add _ (l:=2*a) (j:=2*a+x) (by omega) (by omega),pop0 (l:=2*a+x)
    (by intro z l r p;apply p.2;unfold D;omega),Nat.add_zero,Nat.add_zero]
  exact ⟨popEq (fun _ t r=>survivesB s u t r), popEq (fun _ t r=>survivesC s u t r)⟩

end
end NearPass
