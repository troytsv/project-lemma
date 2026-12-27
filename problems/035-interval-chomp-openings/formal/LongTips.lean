import Orbit
namespace Twins
open JournalSix Fixed Interval
noncomputable section
variable {a c i k h q d n u t j v w : Nat} {P : Board}


theorem Narrow.three (s : Narrow a c i k h q d) (p : i<d) : 3≤h := by
  have := s.sides; have := s.rem;have := s.lo; have := s.hi;have := s.tip
  omega

theorem Narrow.evenLevel (s : Narrow a c i k h q d) (p : i<d) (e : q%2=0) :
    Answer a c (a+i) (num a k i ⟨true,q%2,h-1⟩) := by
  have l := s.left;have r := s.right; have g := s.long
  have r3 := s.three p
  have u := s.fabricates (b:=h-3) (by omega) (by have := s.hi;omega)
  let G : Fork := ⟨q,true,false,false,q+1⟩
  have v : Placed i h q d (h-3) G := by
    refine ⟨by simp [G,Fork.sound],?_,?_,l,r⟩ <;>
      intro x b <;> cases x <;> simp [G,place,Inside,Fork.fits] at * <;> omega
  have v0 := setup u v (by simp [G,Fork.value,e]) (t0:=true) (by simp [G,Fork.openTop,e]) 0
  rw [e]
  apply s.toShape.returns u (x:=⟨true,0,h-1⟩) (by simp [Inside]; omega) v0
  rintro ⟨b,t,j⟩
  cases b <;>
    simp [game,pieces,G,fabric,Cloth,Inside,terminal,Below,Node.mk.injEq] <;> omega

theorem Narrow.oddLevel (s : Narrow a c i k h q d) (p : i<d) (e : q%2=1) :
    Answer a c (a+i) (num a k i ⟨true,q%2,h-1⟩) := by
  have l := s.left;have r := s.right; have g := s.long
  have r3 := s.three p
  have u := s.fabricates (b:=h-3) (by omega) (by have := s.hi;omega)
  let G : Fork := ⟨q,true,true,true,q+1⟩
  have v : Placed i h q d (h-3) G := by
    refine ⟨by simp [G,Fork.sound];omega,?_,?_,l,r⟩ <;>
      intro x b <;> cases x <;> simp [G,place,Inside,Fork.fits] at * <;> omega
  have v0 := setup u v (by simp [G,Fork.value,e]) (t0:=true) (by simp [G,Fork.openTop,e]) 1
  rw [e]
  apply s.toShape.returns u (x:=⟨true,1,h-1⟩) (by simp [Inside]; omega) v0
  rintro ⟨b,t,j⟩
  cases b <;>
    simp [game,pieces,G,fabric,Cloth,Inside,terminal,Below,Node.mk.injEq] <;> omega

theorem Narrow.bar (s : Narrow a c i k h q d) : ¬opening a c (a+i) := by
  by_cases p : d≤i
  · exact (s.lowerTip p).reject
  by_cases e : q%2=0
  · exact (s.evenLevel (by omega) e).reject
  exact (s.oddLevel (by omega) (by omega)).reject

#print axioms Narrow.bar

end
end Twins
