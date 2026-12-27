import NearLineMiddleLowCLiveHigh
import NearLineMiddleLowCWideDone
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


structure OddPlate (a c l t : Nat) (P : Board) : Prop extends Plate a c l t P where
  rem : l%2=1
  top : P (3*a+(l-1))
  span : t≤c-2+l
  start : ∀ i, i<t → P (a+i)
  post : ∀ i, c-2+l<i → i<a → P (a+i)
  hole : ¬P (a+(c-2+l))

def Returns (a c l : Nat) (P : Board) := ∃ t, OddPlate a c l t P

theorem OddPlate.gaps (s : Size a c) (u : OddPlate a c l t P) :
    pop P (a+t) (a+(c-2+l))%2=0 := by
  have := s.width;have := s.offset;have := s.odd;have := s.even
  have := u.lt;have := u.rem;have := u.span;have := u.odd
  have e := u.even
  have n : pop P (a+(c-2+l)) (2*a)+1=2*a-(a+(c-2+l)) := by
    apply cutCount (x:=a+(c-2+l)) (by omega) (by omega)
    intro z b h
    refine ⟨fun p k => u.hole (k ▸ p),fun k => ?_⟩
    rw [←Nat.add_sub_of_le (by omega : a≤z)]
    exact u.post _ (by omega) (by omega)
  unfold above at e
  rw [Gap.add _ (j:=a+t) (by omega) (by omega),
    Gap.add _ (l:=a+t) (j:=a+(c-2+l)) (by omega) (by omega),
    popfull (r:=a+t) (by intro i b h; rw [←Nat.add_sub_of_le b]; exact u.start _ (by omega))] at e
  omega

theorem OddPlate.retain (s : Size a c) (u : OddPlate a c l t P)
    (p : P (a+i)) (q : P (a+j)) (ne : i≠j) (lo : c-1≤v) (od : v%2=1)
    (h : v≤t ∧ v≤i ∧ v≤j ∧ (v=t ∨ v=i ∨ v=j))
    (b : i<c-2+l) (r : j<c-2+l) : OddPlate a c l v (duo a c P (a+i) (a+j)) := by
  have := s.width;have := s.offset;have := u.hi;have := u.lt;have := u.span;have := u.rem
  let Q := duo a c P (a+i) (a+j)
  change OddPlate a c l v Q
  have n : above a Q+2=above a P := duoCount p q (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := u.even
  have d (z : Nat) (l' : z<a+v ∨ a+(c-2+l)≤z) (r' : z<2*a) : Q z ↔ P z :=
    duoSame (by omega) (by omega) (by omega) (by omega)
  refine ⟨⟨duoFrame u.toFrame (by omega) (by omega),u.lt,lo,by omega,od,
    fun i b => (d _ (by omega) (by omega)).mpr (u.low _ b),
    fun i b r => (d _ (by unfold k at b;omega) r).mpr (u.full _ b r), by omega,?_,
    fun z l q => u.fourth _ l q.1.1⟩,u.rem,?_,by omega,
    fun i b => (d _ (by omega) (by omega)).mpr (u.start _ (by omega)),
    fun i b r => (d _ (by omega) (by omega)).mpr (u.post _ b r),fun t => u.hole t.1.1⟩
  · intro z b r;unfold Q;rw [duoEq,u.right _ b r];unfold D;omega
  unfold Q;rw [duoEq]; exact ⟨u.top,by unfold D;omega⟩

theorem OddPlate.pairB (s : Size a c) (u : OddPlate a c l t P)
    (p : P (a+i)) (b : c-2≤i) (v : i<c-2+l) (d : i<t → i%2=1) :
    Answer a c (Returns a c l) (cut a c P (a+i)) := by
  have := s.width;have := s.offset;have := s.even
  have := u.lt;have := u.span;have := u.odd;have := u.lo
  by_cases k : i<t
  · have := d k
    have q := u.start (i+1) (by omega)
    exact .inr ⟨_,survives q (by omega) (by omega),
      i,u.retain s p q (by omega) (by omega) (by omega) (by omega) v (by omega)⟩
  obtain ⟨z,j,r,q,ne⟩ := popOther (by omega) (by omega) p (u.gaps s)
  obtain ⟨m,rfl⟩ := Nat.exists_eq_add_of_le (show a≤z by omega)
  exact .inr ⟨_,survives q (by omega) (by omega),
    t,u.retain s p q (by omega) (by omega) (by omega) (by omega) v (by omega)⟩

#print axioms OddPlate.pairB

end
end NearPass.LowC
