import NearLineMiddleLowCTwoClose
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


def LowSet (a x : Nat) (P : Board) (i : Nat) := 3≤i ∧ i<x ∧ P (a+i)

def Paired (a x : Nat) (P : Board) :=
  ∃ f : Nat → Nat, ∀ i, LowSet a x P i →
    LowSet a x P (f i) ∧ f (f i)=i ∧ i%2≠f i%2 ∧ f i≤i+1

structure One (a c x : Nat) (P : Board) : Prop where
  twin : Twin a c 1 P
  even : above a P%2=0
  no : ¬P (a+2)
  last : P (2*a-1)
  xeq : x=c-2 ∨ x=c-3
  top : x=c-3 → P (a+(c-3))
  guard : H a c P x=1
  spare : 3≤H a c P 1
  start : U a P x%2=0
  pairs : Paired a x P

def Once (a c : Nat) (P : Board) := ∃ x, One a c x P

theorem eOne (s : Size a c) (ext : ExtendedELaw a c) (u : Twin a c 1 P)
    (n : above a P%2=0) (g : P (2*a-1) → 2≤H a c P 1) (ev : EvenMate a c 2 P) :
    Loss a c off P := by
  have := s.offset; have := s.width
  refine ext u.1 (twinBound s (by omega) u) (by omega) (by omega) (by decide)
    ?_ ?_ (by rw [twinC s (by omega) (by omega) u (by omega)]) n ?_ ev
  · intro i v
    have w : i=0 ∨ i=1 := by omega
    rcases w with rfl|rfl
    · exact u.2.2.2.1
    exact u.2.2.2.2.1
  · intro p; have := u.2.2.2.2.2 _ p (by omega); omega
  intro p
  have t := g p; unfold H at t
  rw [Gap.add _ (j:=2*a-1) (by unfold k; omega) (by omega),
    popSingle (l:=2*a-1) (by omega) (by omega) p (by intro z l r _; omega)] at t
  obtain ⟨i,l,r,q⟩ := popPoint (show pop P (a+k a c+1) (2*a-1)≠0 by omega)
  exact ⟨i-(a+k a c),by unfold k; omega,by rwa [Nat.add_sub_of_le (by omega : a+k a c≤i)],
    fun j pj => by have := u.2.2.2.2.2 _ pj (by omega); omega⟩

theorem One.quiet (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (u : One a c x P) : AFree a c P := by
  have := s.width; have := s.offset
  apply aQuiet s ll hl u.twin.1 u.twin.2.1
  intro i _ h _
  by_cases v : 1<i
  · right; rw [twinC s (by decide) (by decide) u.twin v]
  have t := u.spare; unfold H at t h
  rw [Gap.add _ (j:=a+k a c+1) (by omega) (by unfold k; omega)] at h
  omega

theorem One.step (s : Size a c) (u : One a c x P) (v : LowSet a x P i) :
    Answer a c (Once a c) (cut a c P (a+i)) := by
  have := s.offset; have := s.width; have := u.xeq
  obtain ⟨f,t⟩ := u.pairs
  obtain ⟨w,inv,ne,_⟩ := t i v
  obtain ⟨l,r,p⟩ := v; obtain ⟨m,n,q⟩ := w
  have k' : i≠f i := by omega
  obtain ⟨tw,bb⟩ := twinPair s (by omega) u.twin u.even (by omega) (by omega)
    (by omega) (by omega) k' p q
  let Q := duo a c P (a+i) (a+f i)
  have same (j : Nat) (b : 1≤j) : H a c Q j=H a c P j := by
    apply popEq; intro z v w; unfold k at v
    exact duoSame (by omega) (by omega) (by omega) (by omega)
  refine returnB s q (by omega) (by omega) k' ⟨x,tw,bb,fun g => u.no g.1.1,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.last,u.xeq,?_,
    (same _ (by omega)).trans u.guard,?_,?_,f,?_⟩
  · intro e
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.top e)
  · exact (same 1 (by omega)).symm ▸ u.spare
  · have d : U a (duo a c P (a+i) (a+f i)) x+2=U a P x :=
      duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
    have := u.start; omega
  rintro j ⟨k,l',pj⟩
  rw [duoBefore (by omega) (by omega)] at pj
  obtain ⟨⟨j1,j2,j3⟩,a1,a2,a3⟩ := t _ ⟨k,l',pj.1⟩
  refine ⟨⟨j1,j2,(duoSame (by omega) (by omega) ?_ ?_).mpr j3⟩,a1,a2,a3⟩
  · intro e
    have v : f j=i := by omega
    rw [v] at a1; omega
  intro e
  have v : f j=f i := by omega
  rw [v,inv] at a1; omega

#print axioms One.step

end
end NearPass.LowC
