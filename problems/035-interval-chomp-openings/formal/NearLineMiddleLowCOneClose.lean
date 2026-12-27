import NearLineMiddleLowCShift
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


theorem One.exit (s : Size a c) (ext : ExtendedELaw a c) (u : One a c x P)
    (l : x≤i) (r : i<a) (p : P (a+i)) (d : 1<j) (e : j<a) (q : P (a+j))
    (ne : i≠j) (keep : j≤c-2 ∨ i≤c-2)
    (mate : EvenMate a c 2 (duo a c P (a+i) (a+j))) :
    ¬Loss a c off (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := u.xeq
  obtain ⟨v,n⟩ := twinPair s (by omega) u.twin u.even (by omega) r d e ne p q
  apply done (survives q (by omega) (by omega))
  apply eOne s ext v n _ mate
  intro _
  have d : H a c (duo a c P (a+i) (a+j)) 1 + (if k a c+1≤i then 1 else 0) +
      (if k a c+1≤j then 1 else 0)=H a c P 1 := by
    have t : a+k a c+1<2*a := by unfold k; omega
    have m : cut a c P (a+i) (a+j) := survives q (by omega) (by omega)
    have h : H a c (cut a c P (a+i)) 1+(if k a c+1≤i then 1 else 0)=H a c P 1 := by
      split
      · exact dPop (by omega) (by omega) (by omega) p
      exact cPop (by omega) (by omega)
    rw [Nat.add_right_comm,←h]
    apply congrArg (·+_)
    split
    · exact dPop (by omega) (by omega) (by omega) m
    exact cPop (by omega) (by omega)
  have := u.spare
  unfold k at d
  split at d <;> split at d <;> omega

theorem One.high (s : Size a c) (ext : ExtendedELaw a c) (u : One a c x P)
    (l : x≤i) (r : i<a) (p : P (a+i)) :
    ¬Loss a c off (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := u.xeq
  by_cases h : pop (Used a x P) 0 x≠0
  · obtain ⟨j,_,_,q,mn⟩ := popMin h
    have t := shift s u l r q (fun z d => mn z (by omega) d)
    obtain ⟨⟨j1,j2,pj⟩,_⟩ := q
    exact u.exit s ext l r p (by omega) (by omega) pj (by omega) (.inl (by omega)) t
  have empty : ∀ t, 2≤t → t<x → t%2=1 → ¬P (a+t) := by
    intro t d e o q
    exact popVoid (Classical.not_not.mp h) (by omega) e ⟨⟨by omega,e,q⟩,o⟩
  by_cases k' : x=c-2
  · have w := eOne s ext u.twin u.even (by intro _; have := u.spare; omega)
      ⟨id,fun t d e q o => False.elim (empty t d (by omega) o q)⟩
    intro b; exact done p b w
  obtain ⟨j,d,e,q,ne,kv⟩ : ∃ j, 1<j ∧ j<a ∧ P (a+j) ∧ i≠j ∧
      ((i=x ∨ j=x) ∧ (j≤c-2 ∨ i≤c-2)) := by
    by_cases g : i=x
    · exact ⟨a-1,by omega,by omega,by rw [show a+(a-1)=2*a-1 by omega]; exact u.last,
        by omega,by omega⟩
    exact ⟨c-3,by omega,by omega,u.top (by omega),by omega,by omega⟩
  apply u.exit s ext l r p d e q ne kv.2
  refine ⟨id,?_⟩
  intro t tl tr pt o
  rw [duoBefore (by omega) (by omega)] at pt
  exact False.elim (empty t tl (by omega) o pt.1)

theorem oneLaw (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (ext : ExtendedELaw a c) (t : One a c x P) : Loss a c off P := by
  have := s.width; have := s.offset
  apply inductionOnBoard _ _ (show Once a c P from ⟨x,t⟩)
  rintro Q ⟨v,u⟩
  have b := twinBound s (by omega) u.twin
  refine ⟨fun _ p => by have := b _ p; omega,u.quiet s ll hl,?_⟩
  intro z l p
  by_cases j : 2*a≤z
  · exact .inl (twinHigh s hh (by omega) (by omega) u.twin u.even j p)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  have := u.xeq
  by_cases low : i≤1
  · left
    apply hitLow s ll u.twin.1 u.start (by omega) u.guard u.last (by omega)
      p u.twin.2.2.1 u.twin.2.2.2.1
    by_cases w : i=0
    · exact .inl w
    right
    rw [show T a Q i=1 from popSingle (by omega) (by omega) u.twin.2.2.2.1
      (by intro z v r _; omega)]
  have ne : i≠2 := fun e => u.no (e ▸ p)
  by_cases d : i<v
  · exact u.step s ⟨by omega,d,p⟩
  exact .inl (u.high s ext (by omega) (by omega) p)

#print axioms oneLaw

end
end NearPass.LowC
