import StrandUpstairs
import ArchSpanFinal

namespace Interval.Strand
open JournalSix
variable {a c : Nat}

abbrev Middle (a c : Nat) :=
  Local a c off (Rim.first a c) (4*a-3) (field a c) (mark a)

theorem bridge (s : Size a c) (g : Middle a c) (x : Nat) :
    opening a c x ↔ ∃ j : Nat, j+2<c/2 ∧ x=12*a-c+2*j := by
  have :=s.line;have :=s.bound;have :=s.even
  have r : Region a c := by unfold Region;omega
  have h : Local a c off (Physical.Board a c) (8*a-c) (Rim.first a c) off :=
    Current.Wide.Arch.Span.lower (k:=a-c) (n:=c-1)
      ⟨⟨by omega,by omega,by omega,by omega,by omega⟩,by omega,by omega⟩
  have m : ¬mark a (field a c) := by unfold mark field hole;omega
  have first := h.hole (by omega) (fullAfter r (by omega)) (fun f => f)
  have second := g.hole (by omega) (fun _ => .inr (by omega)) m
  rw [physicalOpen r, first]
  constructor
  · rintro ⟨z,e,t⟩
    obtain ⟨i,d,w⟩ := (second z).mp t
    obtain ⟨l,u,o⟩ := (upstairs s i).mp w
    exact ⟨(i-3)/2,by omega,by omega⟩
  rintro ⟨j,t,e⟩
  refine ⟨4*a-3+(3+2*j),by omega,(second _).mpr ⟨3+2*j,rfl,?_⟩⟩
  exact (upstairs s _).mpr (by omega)

theorem edges (s : Size a c) (g : Middle a c) :
    (Physical.start a c (12*a-c) ∧ Physical.start a c (12*a-6)) ∧
    (¬Physical.start a c (15*a-2*c-2) ∧ ¬Physical.start a c (15*a-c-6)) := by
  have :=s.bound;have :=s.even;have :=s.line
  have h := fun x => (Physical.equiv (by omega : c<a)).symm.trans (bridge s g x)
  rw [h,h,h,h]
  refine ⟨⟨⟨0,by omega,by omega⟩,⟨c/2-3,by omega,by omega⟩⟩,?_,?_⟩
  all_goals rintro ⟨j,v,t⟩;omega
#print axioms bridge
#print axioms edges
end Interval.Strand
