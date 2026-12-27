import CCoveMid
import CCoveLeftPath
import CCoveRightPath
namespace Current.Cove
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m : Nat} {P Q : Pos} {l : List Ink}

theorem earlyPath (b : mode p t j) :
    Path key P29 B29 36 (fence a p t ++ band a p t j 0 4) P51 B51 (label t j 4 0) := by
  rcases b with ⟨rfl,v,_,w⟩|rfl|rfl
  · by_cases y : j=2
    · subst j
      exact startCross
    have z : 4≤j := by omega
    have g : band a p 0 j 0 4=band a p 0 4 0 4 := by
      simp [band,tile,
        show (0:Nat)≠j by omega,show (1:Nat)≠j by omega,
        show (2:Nat)≠j by omega,show (3:Nat)≠j by omega,
        show ¬j≤0 by omega,show ¬j≤1 by omega,show ¬j≤2 by omega,show ¬j≤3 by omega]
    rw [g]
    have h : label 0 j 4 0=621 := by simp [label,show ¬j<4 by omega,before]
    rw [h];exact startWait
  · have h : band a p 1 j 0 4=band a p 1 0 0 4 := by simp [band,tile]
    rw [h];exact start1
  have h : band a p 2 j 0 4=band a p 2 0 0 4 := by simp [band,tile]
  rw [h];exact start2

theorem endPath (b : mode p t j) :
    Path key P96 B96 (lamp t) (extra a t) P98 B98 1 := by
  rcases b with ⟨rfl,_⟩|rfl|rfl
  · exact tip0
  · exact tip1
  exact tip2

theorem certificate (s : Size a p n g) (en : n%2=0) (ep : p%2=0) (b : mode p t j) :
    Paper key P0 B0 3 (word a p n g t j) := by
  have := s.start
  have e : 4+2*(p/2-2)=p := by omega
  have first := leftPath s en ep
  have mid := earlyPath (a:=a) b
  have rest := restPath (a:=a) 0 e (by decide) b
  have last := endPath (a:=a) b
  have d := (first.along (mid.along (rest.along last))) [] (done finish endB)
  have h : band a p t j 0 p=band a p t j 0 4++band a p t j 4 (2*(p/2-2)) := by
    conv => lhs; arg 6; rw [← e,Nat.add_comm]
    exact band4 _
  simpa only [word,h,List.append_assoc,List.append_nil] using d
#print axioms certificate
end
end Current.Cove
