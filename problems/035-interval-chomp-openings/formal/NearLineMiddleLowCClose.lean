import NearLineMiddleLowCOddLive
import NearLineMiddleLowCOddWide
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


theorem oddLowC (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (ext : ExtendedELaw a c) (pr : ProtectedLaw a c)
    (u : OddPlate a c l t P) : Loss a c off P := by
  have := s.width;have := s.offset
  have sh := shortLaw s ll hl hh ext
  refine inductionOnBoard (Returns a c l) ?_ ⟨t,u⟩
  rintro Q ⟨b,w⟩
  have := w.rem;have := w.lo;have := w.lt;have := w.span
  obtain ⟨d,_,prev,n⟩ := w.ready s (by omega)
  have free := lowQuiet s ll hl w.toFrame (w.low 0 (by omega)) (fun _ => prev) n
  refine ⟨fun z p => by have := w.zone s _ p;unfold k at this;omega,free,?_⟩
  intro x h p
  by_cases j : 3*a≤x
  · have := w.fourth _ j p
    rw [show x=3*a+(l-1) by omega]
    exact .inl (w.takeD s ll hl hh pr)
  by_cases k' : 2*a≤x
  · exact .inl (nearPair s hh w.toFrame (w.zone s) w.even (w.ct s) k' (by omega) p d)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le h
  by_cases e : i<c-2
  · exact .inl (w.lowB s ll hl hh sh ext e p)
  by_cases t : i<b ∧ i%2=0
  · have v := w.wide (v:=i) (x:=3*a+(l-1)) s p (.inl (by omega))
    exact .inl (done v.2.1 (wideGood s ll hl hh pr v.2.2))
  by_cases g : i<c-2+l
  · exact w.pairB s p (by omega) g (by omega)
  have ne : i≠c-2+l := fun m => w.hole (m ▸ p)
  by_cases y : i≤a-3
  · have v := w.wide (v:=b-1) (x:=2*a+(b-1)) s p (.inr (by omega))
    exact .inl (done v.2.1 (wideGood s ll hl hh pr v.2.2))
  by_cases z : i=a-2
  · subst i;exact .inl (w.prev s sh p)
  rw [show a+i=2*a-1 by omega];exact .inl (w.last s ll hl hh)

end
end NearPass.LowC

namespace NearPass
open Interval NearRim LowC
theorem lowCLaw {a c : Nat} (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (ext : ExtendedELaw a c) (pr : ProtectedLaw a c) : LowCLaw a c := by
  intro P i v l m
  by_cases e : i%2=0
  · exact evenLowC s ll hl hh ext v l e
  have := s.width; have := s.offset
  rw [Nat.add_assoc a (c-1)]
  refine ⟨survives (v.C _ (by omega) (by omega)) (by omega) (by omega),?_⟩
  obtain ⟨u,b,d⟩ := entry s v l m
  have j : LowC.firstB c i=c-2+i := by unfold LowC.firstB;omega
  exact oddLowC s ll hl hh ext pr
    ⟨u,by omega,d (by omega),by omega,fun t h => (b t (by omega)).mpr (by omega),
      fun t l r => (b _ r).mpr (by omega),fun p => ((b _ (by omega)).mp p) (by omega)⟩

#print axioms lowCLaw
end NearPass

