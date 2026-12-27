import NearLineMiddlePassShiftOne
namespace NearPass.Origin
open Interval NearRim Hall
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem oddOne (s : Size a c) (f : AtZero a c P) (u : above a P%2=0)
    (e : ¬Signal a c P) (v : Peak a c h P) (w : F a c P=1)
    (m : FirstB a P b) (o : b%2=1) (j : h≤b) :
    Shift a c P := by
  have := s.width; have := s.offset; have := s.even; have := v.limit s f
  have d : c-1<k a c := by unfold k; omega
  have p := v.force s f (i:=h+1) (by omega) (by omega)
  have l : b≤h+1 := Nat.le_of_not_gt (fun t => m.2.2 _ (by omega) t p)
  by_cases k' : b=h
  · apply neutral s f u v w m.1 (by omega) (.inl (by omega)) m.2.1
    rintro ⟨i,_,_,_,m',o',_⟩
    have nxt : FirstB a (cut a c P (a+b)) (h+1) := by
      refine ⟨by omega,survives p (by omega) (by omega),?_⟩
      intro y z r t
      by_cases a' : y=b
      · exact t.2 (.inl (by omega))
      exact m.2.2 y z (by omega) t.1
    have := unique m' nxt; omega
  have cnt := countNeutral s f u v
  have lo : pop P (a+1) (a+h+1)=0 := pop0 (by
    intro z y r t
    exact m.2.2 (z-a) (by omega) (by omega) (by rwa [show a+(z-a)=z by omega]))
  have hs : H a c P b%2=1 := by
    unfold H; rw [show a+k a c+b=a+k a c+h+1 by omega];omega
  have q : P (a+(k a c+b)) := by
    by_cases t : P (a+(k a c+b))
    · exact t
    have o' : pop P (a+k a c+b) (a+k a c+(b+1))=0 := pop0 (by
      intro z y r g; exact t (by rwa [show a+(k a c+b)=z by omega]))
    have h' := noFlag s f e m o (by omega)
    unfold H at hs h'
    rw [Gap.add _ (j:=a+k a c+(b+1)) (by omega) (by unfold k; omega),o'] at hs
    omega
  have d' : k a c+b<a := by unfold k;omega
  apply neutral s f u v w (by omega) d' (.inr (by omega)) q
  rintro ⟨i,x,y,g,m',_,n,r⟩
  have eq := unique m' (carry s m (by omega) (by omega))
  have n' : U a (cut a c P (a+(k a c+b))) x=U a P x := cPop (by omega) (by omega)
  have r' : H a c (cut a c P (a+(k a c+b))) x=H a c P x := cPop (by omega) (by omega)
  exact e ⟨b,x,y,by omega,m,o,by omega,by omega⟩

theorem findShift (s : Size a c) (f : AtZero a c P) (u : above a P%2=0)
    (w : F a c P%2=1) : Shift a c P := by
  by_cases e : Signal a c P
  · exact highFlag s f u w e
  obtain ⟨b,r,m⟩ := chosenB s f w
  obtain ⟨h,v⟩ := peak s w
  by_cases k' : b%2=1 ∧ b<h
  · exact topDelete s f u w e v m k'.1 k'.2
  by_cases q : F a c P=1
  · by_cases j : b%2=1
    · exact oddOne s f u e v q m j (by omega)
    exact smallOne s f u v q m r (by omega)
  exact reducePeak s f u e v m r (by omega) q

#print axioms findShift

end
end NearPass.Origin
