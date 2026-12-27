import TinyEightPass
import EightJetEnd

namespace Interval
open JournalSix

namespace Eight
open Shelf
variable {a:Nat}

theorem lastStage (lo:31≤a) (o:a%2=1) :
    Local a 8 (Jet.trigger a) (Jet.initial a) (3*a-14) allPts off where
  below P h := by
    refine ⟨?_,fun t=>False.elim t⟩
    rintro (w|⟨j,u,v⟩)
    · exact (Jet.startBoard lo o h.1).dark w
    exact (Jet.startBoard lo o h.1).clear Jet.End.verified _ u v
  strip _ _ _ h _ := False.elim (h trivial)

theorem silence (lo:31≤a) (o:a%2=1) :
    Silent a 8 (Physical.Board a 8) (20*a-21) := by
  have h:Local a 8 (Shelf.trigger a 4) (field a 4) (a-1) (Jet.initial a) (Jet.trigger a) :=
    Locks.localLaw lo (.inr rfl)
  have u:=h.link (fun _ l=>.inr (by omega)) (fun j _=>.inr (by unfold rest;omega))
    (by omega) (lastStage lo o)
  have r:Region a 8:=by unfold Region;omega
  have w:=(upstream lo o).link (fun _ l=>.inr (by unfold rest;omega))
    (fun j _=>fullAfter r (by omega) j) (by omega) u
  rw [show 16*a-6+(a-1+(3*a-14))=20*a-21 by omega] at w
  intro Q f x l p
  apply (w.below Q ⟨f,?_⟩).mp (.inr ⟨x,l,p⟩)
  intro y b z;apply f.2.1 _ _ b
  apply Nat.lt_of_not_ge
  exact fun y0=>z ⟨y-(20*a-21),trivial,by omega⟩
end Eight

theorem eightOdd (a:Nat) (lo:31≤a) (o:a%2=1) : ∀ x,¬opening a 8 x := by
  intro x
  rw [Eight.transfer lo o (Eight.Jet.dark lo o)]
  rintro ⟨j,_,p⟩
  exact Eight.Jet.noOpen lo o j p

theorem eightSecond (a:Nat) (lo:31≤a) (o:a%2=1) :
    Wins a 8 .B (S a 8) ∧ Physical.Lost a 8 (Physical.Board a 8) := by
  have h:8<a:=by omega
  have r:Region a 8:=by unfold Region;omega
  have eq:Physical.positive (S a 8)=Physical.Board a 8:=by
    funext y
    exact propext (and_congr_right (fun _=>Physical.monoid h))
  have w:Wins a 8 .B (S a 8):=by
    rw [represent r S.empty,eq]
    refine recursion.mpr ⟨fun t=>t,?_⟩
    rintro ⟨x,p⟩
    exact eightOdd a lo o x ((physicalOpen r).mpr p)
  exact ⟨w,by rw [←eq];exact (Physical.loses h S.empty).mp w⟩

#print axioms Eight.silence
#print axioms eightOdd
#print axioms eightSecond
end Interval
