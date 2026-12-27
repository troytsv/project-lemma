import NearLineMiddleHighAChoose
namespace NearPass.High
open Interval NearRim
noncomputable section
variable {a c i j x y z b r t : Nat} {P : Board}

theorem next (s : Size a c) (u : Win a c r P) (f : FanLaw a c)
    (l : b<c-2) (m : MinB a P b) (v : b<r) (q : P (a+k a c+b)) :
    U a P (c-1)=1 := by
  have := s.width; have := s.offset
  have h := gate (t:=c-1) s u (by omega) (by unfold d; omega)
  have j := short s u f
  have e : U a P (b+1)=1 := by
    apply popSingle (by omega) (by omega) m.1
    intro y i g p
    by_cases z : y=a+b
    · exact z
    exact False.elim (m.2 (y-a) (by omega) (by rwa [show a+(y-a)=y by omega]))
  by_cases z : pop P (a+(b+1)) (a+(c-2))=0
  · unfold U at *
    rw [Gap.add _ (j:=a+(b+1)) (by omega) (by omega),e,z] at j
    have h' := Gap.add P (l:=a) (j:=a+(b+1)) (r:=a+(c-2)) (by omega) (by omega)
    rw [e,z] at h'
    have g := Rim.proper P (a+(c-2))
    rw [show a+(c-1)=a+(c-2)+1 by omega,pop,ite_eq_left (show a≤a+(c-2) by omega)] at h ⊢
    omega
  obtain ⟨y,i,j',p,w⟩ := popMin z
  have t : U a P (y+1-a)=2 := by
    unfold U at *
    rw [show a+(y+1-a)=y+1 by omega,pop,ite_eq_left (show a≤y by omega),bit1 p,
      Gap.add _ (j:=a+(b+1)) (by omega) (by omega),e,pop0 w]
  have g := test (x:=y+1-a) s u f (by omega)
  exact False.elim (cutOff s u f l m v q (.inr ⟨y+1-a,by omega,by unfold d; omega,by omega,by omega⟩))

end
end NearPass.High

namespace NearPass
open Interval NearRim High
theorem highLaw {a c : Nat} (s : Size a c) (f : FanLaw a c) : HighLaw a c := by
  intro P h r l p
  have u : Win a c r P := ⟨h,l,p⟩
  have := s.width; have := s.offset
  obtain ⟨b,k,m⟩ := minLow s u f
  refine ⟨fun _ l t => missing s u l t,gate s u (by omega) (by unfold d; omega),
    short s u f,far s u f,⟨b,k,m,?_,fun _ l p => least s u f k m l p,
    fun l p => High.next s u f k m l p⟩,fun _ h => test s u f h⟩
  by_cases e : b%2=0
  · obtain ⟨i,j⟩ := evenBad s u f k m e
    exact False.elim (cutOff s u f k m i j (.inl e))
  omega

#print axioms highLaw
end NearPass
