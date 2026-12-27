import EightHead
import TinyEightLocks
import TinyEightLowLate
import EightHeadUEarly
import EightHeadNext
import EightHeadPort
import FreezeChain
import ArchSpanFinal

namespace Interval.Eight
open Shelf
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 40000
variable {a g x : Nat}

theorem shelfLaw (lo:31≤a) (o:a%2=1) (hg:g=3∨g=4) :
    Local a 8 (Regular.mark a g) allPts (base a g) (field a g) (Shelf.trigger a g) := by
  apply Shelf.localLaw lo o hg
  constructor
  · intro P i d l
    by_cases r:i<6
    · exact River.denial lo o hg d.front (fun z h=>d.full z (by omega)) (by omega)
    exact River.wide lo o hg (fun z h=>d.full z (by omega)) (by omega) (by omega)
  intro P i d l r
  exact Sunset.late lo o hg (Roof.basic lo o hg) d.front d.full d.high l r

theorem upstream (lo:31≤a) (o:a%2=1) :
    Local a 8 off (Physical.Board a 8) (16*a-6) (field a 4) (Shelf.trigger a 4) := by
  have s:Current.Wide.Arch.Span.Data a 8 (a-8) 7:=
    ⟨⟨rfl,by omega,by decide,by omega,by omega⟩,rfl,by omega⟩
  have r:=s.toSize.region
  have h:=Current.Wide.Arch.Span.lower s
  have h1:=h.link (fun j l=>.inr (by omega)) (fun j _=>fullAfter r (by omega) j) (by omega)
    (Head.localLaw lo o)
  have h2:=h1.link (fun _ _=>trivial) (fun j _=> fullAfter r (by omega) j)
    (by unfold base;omega) (shelfLaw lo o (.inl rfl : 3=3 ∨ 3=4))
  have h3:=h2.link (fun _ l=>.inr (by unfold rest;omega))
    (fun j _=>fullAfter r (by omega) j) (by unfold rest;omega)
    (Locks.localLaw lo (.inl rfl : 3=3 ∨ 3=4))
  have h4:=h3.link (fun _ l=>.inr (by omega)) (fun j _=>fullAfter r (by omega) j)
    (by omega) (Port.localLaw lo o)
  have h5:=h4.link (fun _ l=>.inr (by omega)) (fun j _=>fullAfter r (by omega) j)
    (by omega) (Next.localLaw lo o)
  have h6:=h5.link (fun _ _=>trivial) (fun j _=>fullAfter r (by omega) j)
    (by unfold base;omega) (shelfLaw lo o (.inr rfl : 4=3 ∨ 4=4))
  rw [show 8*a-8+a+base a 3+rest a 3+(a+9)+a+base a 4=16*a-6 by unfold base rest;omega] at h6
  exact h6

theorem transfer (lo:31≤a) (o:a%2=1) (e:¬Jet.trigger a (Jet.initial a)) (x:Nat) :
    JournalSix.opening a 8 x ↔ ∃ j,x=17*a-7+j ∧ goodAt a 8 (Jet.trigger a) (Jet.initial a) j := by
  have r:Region a 8:=by unfold Region;omega
  have h:¬Shelf.trigger a 4 (field a 4):=Locks.inactive lo (.inr rfl) (fun _ b=>.inl b)
    (fun _ _ _=>.inr (by omega))
  have f:= (upstream lo o).hole (by unfold rest;omega) (fullAfter r (by omega)) h
  have last : Local a 8 (Shelf.trigger a 4) (field a 4) (a-1) (Jet.initial a) (Jet.trigger a):=
    Locks.localLaw lo (.inr rfl)
  have l:=last.hole (by omega) (fun _=>.inr (by unfold rest;omega)) e
  rw [physicalOpen r,f]
  constructor
  · rintro ⟨i,u,w⟩
    obtain ⟨j,z,p⟩:=(l _).mp w
    exact ⟨_,by omega,p⟩
  rintro ⟨j,z,p⟩
  exact ⟨a-1+j,by omega,(l _).mpr ⟨_,rfl,p⟩⟩

#print axioms shelfLaw
#print axioms upstream
#print axioms transfer
end
end Interval.Eight
