import NearLineMiddleRidgeOneBase
import NearLineMiddlePassOrigin
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

structure LastTwo (a c : Nat) (P : Board) extends Frame a c P where
  row : ∀ z,a≤z → z<2*a → (P z ↔ z≠2*a-1 ∧ z≠a+k a c+1)
  zero : P (2*a)
  gap : ¬P (2*a+1)
  line : pairs P (2*a+2) (2*a+k a c)
  tip : P (2*a+k a c)
  roof : ∀ z,P z → z≤2*a+k a c

theorem LastTwo.n (s : Size a c) (u : LastTwo a c P) : above a P+2=a := by
  have := s.width;have := s.offset;have ke : k a c=a+1-c := rfl
  have n := popDrop (P:=fun z=>z≠2*a-1) (Q:=P) (x:=a+k a c+1)
    (by omega : a≤a+k a c+1) (by omega : a+k a c+1<2*a) (by omega) u.row
  have g : pop (fun z=>z≠2*a-1) a (2*a)+1=2*a-a :=
    cutCount (x:=2*a-1) (by omega) (by omega) (fun _ _ _=>Iff.rfl)
  unfold above;omega

theorem LastTwo.free (s : Size a c) (u : LastTwo a c P) : AFree a c P := by
  have := s.width;have := s.offset;have ke : k a c=a+1-c := rfl
  exact LowC.aQuiet s (lowLaw s) (Table.highRule s) u.toFrame
    ((u.row _ (by omega) (by omega)).mpr (by omega))
    (fun _ _ _ p=>False.elim (((u.row _ (by omega) (by omega)).mp p).1 rfl))

theorem LastTwo.tag (s : Size a c) (u : LastTwo a c P)
    (b : a+2≤x) (h : x<2*a) (p : P x) : ¬Loss a c off (cut a c P x) := by
  have := s.width;have := s.offset;have := s.even;have := s.odd
  have ke : k a c=a+1-c := rfl
  have := (u.row _ (by omega) h).mp p
  let y := if x=a+2 then a+3 else a+2
  let Q:=duo a c P x y
  have d : (x=a+2 ∧ y=a+3) ∨ (x>a+2 ∧ y=a+2) := by unfold y;split <;> omega
  have q := (u.row y (by omega) (by omega)).mpr (by omega)
  have n : above a Q+2=above a P := duoCount p q (by omega)
    (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := u.n s
  have low (z : Nat) (l : a≤z) (r : z<2*a) :
      Q z ↔ (z≠2*a-1 ∧ z≠a+k a c+1) ∧ z≠x ∧ z≠y := by
    unfold Q;rw [duoBefore (by omega) (by omega),u.row _ l r]
  have tail (z : Nat) (j : Q z) : z≤2*a := by
    have := u.roof _ j.1.1
    have w : z≠2*a+1 := fun e=>u.gap (e ▸ j.1.1)
    have := j.1.2;have := j.2;unfold D at *;omega
  refine done (survives q (by omega) (by omega))
    (Origin.origin (P:=Q) s (lowLaw s) (Table.highRule s)
      ⟨⟨duoFrame u.toFrame (by omega) (by omega),
        (low _ (by omega) (by omega)).mpr (by omega),fun j=>((low _ (by omega) (by omega)).mp j).1.1 rfl,
        (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.zero,
        fun z j=>by have := tail z j;omega,fun z j _=>by have := tail z j;omega⟩,by omega,
      .inl ⟨by unfold F;rw [pop0 (by intro z l r p;have := tail z p;omega)],?_⟩⟩)
  have f : Origin.FirstB a Q 1 := ⟨by omega,(low _ (by omega) (by omega)).mpr (by omega),by intros;omega⟩
  by_cases v : a+k a c+2≤x
  · refine ⟨1,2,by omega,by omega,f,rfl,?_,?_⟩
    · unfold U;rw [popfull (by intro z h r;rw [low _ h (by omega)];omega)];omega
    unfold H;rw [Gap.add _ (j:=2*a-1) (by omega) (by omega),
      pop0 (l:=2*a-1) (by intro z h r;rw [low _ (by omega) r];omega)]
    have g : pop Q (a+k a c+2) (2*a-1)+1=2*a-1-(a+k a c+2) :=
      cutCount (x:=x) (by omega) (by omega) (by intro z h r;rw [low _ (by omega) (by omega)];omega)
    omega
  refine ⟨1,3,by omega,by omega,f,rfl,?_,?_⟩
  · have m : U a Q 3+1=a+3-a := cutCount (x:=a+2)
      (by omega) (by omega) (by intro z h r;rw [low _ h (by omega)];omega)
    omega
  have m : H a c Q 3+1=2*a-(a+k a c+3) := cutCount (x:=2*a-1)
    (by omega) (by omega) (by intro z h r;rw [low _ (by omega) r];omega)
  omega

#print axioms LastTwo.tag
end
end NearPass.Index
