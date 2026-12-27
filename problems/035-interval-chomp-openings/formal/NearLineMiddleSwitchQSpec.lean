import NearLineMiddlePassFlexSpec
import NearLineMiddleSwitchLines
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Fold Switch


theorem lastMask (s : Size a c) (tall : Tall a c) (o : ¬Inner c t) :
    LowDLaw a c (a-4) 14 t false := by
  intro P f x _ _ p
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.pos;have :=f.edge;unfold Inner at o
  have g : Flex a c (a-4) P := ⟨f.toCore,by omega,f.stamp.not .p rfl,f.limit⟩
  apply (recursion.mp (tall.six g (f.stamp.not .z rfl) (f.stamp.has .y rfl)
    (f.stamp.has .x rfl) (by simpa using f.top rfl) _)).2 ⟨_,p⟩
  have row : ∀ z,3*a≤z → z<3*a+(c-2) → (P z ↔ z≠3*a+t) := by
    intro z l v
    by_cases j : z=3*a
    · subst z;exact iff_of_true (f.stamp.has .o rfl) (by omega)
    exact f.gap _ (by omega) v
  have first : ∀ i,i≤t → i%2=0 → Trace P (3*a) (3*a+i) 2 := by
    intro i d e
    apply Trace.extend .empty (by omega) (by omega) (by omega) _ (by omega)
    intro z j v m
    rw [row _ (by omega) (by omega),row _ (by omega) (by omega)];omega
  by_cases d : t=c-3
  · refine ⟨c-4,by omega,by omega,(row _ (by omega) (by omega)).mpr (by omega),
      (first _ (by omega) (by omega)).weaken (by omega),?_⟩
    intro z l v;rw [row _ (by omega) (by omega)];omega
  refine ⟨c-3,by omega,by omega,(row _ (by omega) (by omega)).mpr (by omega),
    ?_,by intros;omega⟩
  have j :=(first t (by omega) (by omega)).skip (fun p=>(row _ (by omega) (by omega)).mp p rfl)
  apply (j.weaken (by omega : 2≤3)).extend (by omega) (by omega) (by omega) _ (by omega)
  intro z l v m;rw [row _ (by omega) (by omega),row _ (by omega) (by omega)];omega

structure Crest (a c t : Nat) (P : Board) : Prop extends Flex a c (a-4) P where
  pos : 0<t
  oddT : t%2=1
  lim : t<c-3
  zed : P (3*a-3)
  pen : P (3*a-2)
  last : P (3*a-1)
  noTip : ¬P (4*a-5)
  zero : ¬P (3*a)
  start : pairs P (3*a+1) (3*a+t)
  gap : ¬P (3*a+t)
  suffix : ∀ z,3*a+t<z → z<3*a+(c-2) → P z
  hold : t=c-5 → P (3*a+(t-2)) ∧ P (3*a+(t-1))

#print axioms lastMask
end
end NearPass.Index
