import NearLineMiddleProtectedHingePanel
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open LowC Guarded

theorem Panel.gaps (s : Size a c) (u : Panel a c l w t P) :
    pop P (a+t) (a+(c-1+w))%2=0 := by
  have := s.width;have := s.offset;have := s.odd;have := s.even
  have := u.near;have := u.below;have := u.lt;have := u.rem;have := u.span;have := u.odd
  have e := u.even;have := u.pair
  have n : pop P (a+(c-1+w)) (2*a)+1=2*a-(a+(c-1+w)) := by
    apply cutCount (x:=a+(c-1+w)) (by omega) (by omega)
    intro z b h
    refine ⟨fun p k => u.hole (k ▸ p),fun k => ?_⟩
    rw [←Nat.add_sub_of_le (by omega : a≤z)]
    exact u.post _ (by omega) (by omega)
  unfold above at e
  rw [Gap.add _ (j:=a+t) (by omega) (by omega),
    Gap.add _ (l:=a+t) (j:=a+(c-1+w)) (by omega) (by omega),
    popfull (r:=a+t) (by intro i b h; rw [←Nat.add_sub_of_le b]; exact u.start _ (by omega))] at e
  omega

theorem Panel.retain (s : Size a c) (u : Panel a c l w t P)
    (p : P (a+i)) (q : P (a+j)) (ne : i≠j) (lo : c-1≤v) (od : v%2=1)
    (h : v≤t ∧ v≤i ∧ v≤j ∧ (v=t ∨ v=i ∨ v=j))
    (b : i<c-1+w) (r : j<c-1+w) : Panel a c l w v (duo a c P (a+i) (a+j)) := by
  have := s.width;have := s.offset;have := u.hi;have := u.near;have := u.below;have := u.lt;have := u.span;have := u.rem
  let Q := duo a c P (a+i) (a+j)
  change Panel a c l w v Q
  have n : above a Q+2=above a P := duoCount p q (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := u.even
  have d (z : Nat) (l' : z<a+v ∨ a+(c-1+w)≤z) (r' : z<2*a) : Q z ↔ P z :=
    duoSame (by omega) (by omega) (by omega) (by omega)
  refine ⟨duoFrame u.toFrame (by omega) (by omega),u.lt,lo,by omega,od,
    fun i b => (d _ (by omega) (by omega)).mpr (u.low _ b),
    fun i b r => (d _ (by unfold k at b;omega) r).mpr (u.full _ b r), by omega,?_,
    fun z l q => u.fourth _ l q.1.1,u.rem,?_,by omega,
    fun i b => (d _ (by omega) (by omega)).mpr (u.start _ (by omega)),
    fun i b r => (d _ (by omega) (by omega)).mpr (u.post _ b r),fun t => u.hole t.1.1,u.near,u.pair,u.below,?_⟩
  · intro z b r;unfold Q;rw [duoEq,u.right _ b r];unfold D;omega
  · unfold Q;rw [duoEq]; exact ⟨u.top,by unfold D;omega⟩
  exact u.aligned.byEq (by have := u.pair;omega) (by intro z f g;unfold Q;rw [duoEq];exact and_iff_left (by unfold D;omega))

theorem Panel.pairB (s : Size a c) (u : Panel a c l w t P)
    (hI : ∀ Q, (∀ z,Q z → P z) → I Q) (p : P (a+i)) (b : c-2≤i) (v : i<c-1+w) (d : i<t → i%2=1) :
    Answer a c (More a c l w I) (cut a c P (a+i)) := by
  have := s.width;have := s.offset;have := s.even
  have := u.near;have := u.below;have := u.lt;have := u.span;have := u.odd;have := u.lo;have := u.lt;have := u.pair
  by_cases k : i<t
  · have := d k
    have q := u.start (i+1) (by omega)
    exact .inr ⟨_,survives q (by omega) (by omega),
      i,u.retain s p q (by omega) (by omega) (by omega) (by omega) v (by omega),hI _ (fun _ q=>q.1.1)⟩
  obtain ⟨z,j,r,q,ne⟩ := popOther (by omega) (by omega) p (u.gaps s)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show a≤z by omega)
  exact .inr ⟨_,survives q (by omega) (by omega),
    t,u.retain s p q (by omega) (by omega) (by omega) (by omega) v (by omega),hI _ (fun _ q=>q.1.1)⟩

#print axioms Panel.pairB

end
end NearPass.Hinge
