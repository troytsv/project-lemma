import NearLineMiddleProtectedHingeExchange
import NearLineMiddleAnchorPenRet
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open LowC Guarded

theorem Panel.higher (s : Size a c) (u : Panel a c l w t P) (high : k a c≤i)
    (p : P (a+i))
    (either : (c-2≤i ∧ i<t ∧ i%2=0 ∧ x=3*a+w ∧ v=i) ∨
      (c-1+w<i ∧ i≤a-3 ∧ x=2*a+(t-1) ∧ v=t-1)) :
    P x ∧ cut a c P (a+i) x ∧ Wide a c l (duo a c P (a+i) x) := by
  have := s.width;have := s.offset;have := s.even
  have := u.pair;have := u.near;have := u.below;have := u.lt;have := u.odd;have := u.span;have := u.lo;have := u.rem
  have km : k a c=a+1-c := rfl
  have p' : P x := by
    rcases either with ⟨_,_,_,rfl,_⟩|⟨_,_,rfl,_⟩
    · exact u.top
    exact (u.right _ (by omega) (by omega)).mpr (by omega)
  refine ⟨p',⟨p',by unfold D;omega⟩,?_⟩
  let Q := duo a c P (a+i) x
  change Wide a c l Q
  have cq (z : Nat) (h : 2*a≤z) : Q z ↔ z<2*a+v ∧ z≠2*a+l := by
    unfold Q;rw [duoEq]
    by_cases b : z<3*a
    · rw [u.right _ h b];unfold D;omega
    refine iff_of_false (fun j => ?_) (by omega)
    have := u.fourth _ (by omega) j.1;unfold D at j;omega
  have low (z : Nat) (b : z<a+(c-2) ∨ 2*a-2≤z) (d : z<2*a) : Q z ↔ P z :=
    duoSame (by omega) (by omega) (by omega) (by omega)
  have n : above a Q=above a (cut a c P (a+i)) := cPop (by omega) (by omega)
  have n' : above a (cut a c P (a+i))+1=above a P := dPop (by omega) (by omega) (by omega) p
  have := u.even
  refine ⟨duoFrame u.toFrame (by omega) (by omega),?_,by omega,u.lt,u.rem,
    fun i r => (cq _ (by omega)).mpr (by omega),fun t => by have := (cq _ (by omega)).mp t;omega,
    fun i b => (low _ (by omega) (by omega)).mpr (u.low _ b),
    (low _ (by omega) (by omega)).mpr (u.full _ (by omega) (by omega)),
    (low _ (by omega) (by omega)).mpr (u.full _ (by omega) (by omega)),
    by omega,?_,?_⟩
  · intro z t
    by_cases h : z<2*a
    · omega
    have := (cq _ (by omega)).mp t;omega
  · have ct : T a Q (c-2)+1=2*a+(c-2)-2*a := by
      apply cutCount (x:=2*a+l) (by omega) (by omega)
      intro z b r;rw [cq _ b];omega
    omega
  intro z b r h; rw [cq _ (by omega),cq _ (by omega)];omega


structure Dusk (a c l t : Nat) (P : Board) extends Frame a c P where
  odd : l%2=1
  high : l<c-2
  low : 3≤l
  start : c-1≤t
  top : t≤2*c-5
  parity : t%2=1
  even : above a P%2=0
  row : ∀ i,i<c-2 → P (a+i)
  right : ∀ z,2*a≤z → (P z ↔ z<2*a+t ∧ z≠2*a+l)

theorem Dusk.size (s : Size a c) (u : Dusk a c l t P) : T a P a%2=0 := by
  have := s.width;have := s.offset;have := u.start;have := u.top;have := u.parity;have := u.high
  have v : pop P (2*a) (2*a+t)+1=2*a+t-2*a :=
    cutCount (x:=2*a+l) (by omega) (by omega)
      (fun i b h => (u.right _ b).trans (and_iff_right h))
  unfold T; rw [Gap.add _ (j:=2*a+t) (by omega) (by omega),
    pop0 (l:=2*a+t) (by intro i b h p;have := (u.right _ (by omega)).mp p;omega)]
  omega

theorem Dusk.aboveC (s : Size a c) (u : Dusk a c l t P) (b : 2*a≤x) (p : P x) :
    x<2*a+k a c := by
  have := s.width;have := s.offset;have := u.top;have := (u.right _ b).mp p
  unfold k;omega

theorem Panel.dusk (s : Size a c) (u : Panel a c l w t P)
    (b : c-1+w<i) (h : i<k a c) (d : x=2*a-2 ∨ x=2*a-1) :
    Dusk a c l t (duo a c P (a+i) x) := by
  have := s.width;have := s.offset;have := u.lt;have := u.lo;have := u.span
  have := u.below;have := u.near;have := u.hi
  have ke : k a c=a+1-c := rfl
  have n : above a (duo a c P (a+i) x)+2=above a P :=
    duoCount (u.post _ b (by omega)) (u.full _ (by omega) (by omega)) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := u.even
  refine ⟨duoFrame u.toFrame (by omega) (by omega),u.rem,u.lt,by omega,u.lo,u.hi,u.odd,by omega,
    fun i v=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.low _ v),?_⟩
  intro z j;rw [duoEq]
  by_cases e : z<3*a
  · rw [u.right _ j e];unfold D;omega
  exact iff_of_false (fun q=>by have := u.fourth _ (by omega) q.1;unfold D at q;omega) (by omega)

#print axioms Panel.higher
#print axioms Panel.dusk
end
end NearPass.Hinge
