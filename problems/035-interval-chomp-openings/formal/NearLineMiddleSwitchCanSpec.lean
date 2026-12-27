import NearLineMiddlePassCanSpec
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor Two
variable {R : Board} {p u e : Nat}
set_option maxHeartbeats 1800000
structure Awning (a c l : Nat) (P : Board) : Prop extends Frame a c P where
  lo : 3≤l
  odd : l%2=1
  hi : l≤c-7
  row : ∀ z, a≤z → z<2*a → P z
  left : ∀ z, 2*a≤z → z<2*a+k a c → (P z ↔ z≠2*a+l)
  zero : P (2*a+k a c)
  gap : ¬P (3*a-2)
  stop : ¬P (3*a-4)
  tail : pop P (2*a+k a c) (3*a-1)%2=0
  strip : pairs P (3*a) (3*a+(l-1))
  limit : ∀ z, P z → z<3*a+(l-1) ∨ 3*a+k a c+l≤z ∧ z<4*a-4

structure Calm (a c l : Nat) (P : Board) : Prop extends Awning a c l P where
  first : ¬P (3*a-1)
  even : pop P (3*a+k a c+l) (4*a-4)%2=0

structure CanRail (a c l h : Nat) (P : Board) : Prop extends Awning a c l P where
  near : l<h
  top : h≤c-6
  even : h%2=0
  head : ∀ z, 2*a+k a c≤z → z<2*a+k a c+h → P z
  rest : pairs P (2*a+k a c+h) (3*a-5)
  last : P (3*a-1)
  special : P (3*a-5) ↔ P (3*a-3)
  upper : ∀ z, 3*a+k a c+l≤z → (P z ↔ z<3*a+k a c+h)

def CalmLaw (a c : Nat) := ∀ {P l}, Calm a c l P → Loss a c off P

theorem Awning.prefixC (s : Size a c) (u : Awning a c l P) (b : i≤k a c) :
    T a P i = if l<i then i-1 else i := by
  have := s.width;have := s.offset
  split
  · have m:= Spine.missingCount (P:=P) (l:=2*a) (r:=2*a+i) (i:=2*a+l)
      (by omega) (by omega) (by intro z d h;exact u.left _ d (by omega))
    unfold T;omega
  unfold T;rw [popfull (by intro z j t;exact (u.left _ j (by omega)).mpr (by omega))];omega

theorem Awning.small (s : Size a c) (u : Awning a c l P) :
    U a P (c-2)%2=0 := by
  have := s.width;have := s.offset;have := s.even
  unfold U;rw [popfull (fun _ b d=>u.row _ b (by omega))];omega

theorem Awning.free (s : Size a c) (u : Awning a c l P) : AFree a c P := by
  have :=s.width;have :=s.offset
  exact LowC.lowQuiet s (lowLaw s) (Table.highRule s) u.toFrame
    (u.row _ (by omega) (by omega)) (fun _=>u.row _ (by omega) (by omega)) (u.small s)

theorem Awning.lastB (s : Size a c) (f : Awning a c l P) : goodAt a c off (cut a c P (2*a-1)) (a+1) := by
  have := s.width;have := s.offset;have := s.odd;have := s.even
  have := f.hi
  have kk : k a c=a+1-c := rfl
  let Q := duo a c P (2*a-1) (a+1)
  have b : ∀ z, a≤z → z<2*a → (Q z ↔ z≠2*a-1 ∧ z≠a+1) := by
    intro z j t;unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (f.row _ j t)]
  have lo:=f.lo
  have w : ∀ z, 2*a≤z → (Q z ↔ z=2*a ∨ 2*a+k a c+1≤z ∧ z<3*a-1 ∧ P z) := by
    intro z j;unfold Q;rw [duoEq];unfold D
    have :=(f.left (2*a) (by omega) (by omega)).mpr (by omega)
    by_cases d:z=2*a
    · subst z;rw [and_iff_right this];omega
    exact ⟨fun p=>.inr ⟨by omega,by omega,p.1⟩,fun p=>by rcases p with e|⟨_,_,q⟩;omega;exact ⟨q,by omega,by omega⟩⟩
  have y : above a Q+2=above a P :=
    duoCount (a:=a) (f.row _ (by omega) (by omega)) (f.row _ (by omega) (by omega))
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have := show above a P=2*a-a from popfull f.row
  refine ⟨survives (f.row _ (by omega) (by omega)) (by omega) (by omega),?_⟩
  apply (Table.origin s).odd (P:=Q) (b:=2) _ (by omega) _ _ rfl
  · refine ⟨duoFrame f.toFrame (by omega) (by omega),
      (b _ (by omega) (by omega)).mpr (by omega),
      fun p=>by have := (b _ (by omega) (by omega)).mp p;omega,
      (w _ (by omega)).mpr (by omega),?_,?_⟩
    · intro z p;by_cases t : 2*a≤z
      · have := (w _ t).mp p;omega
      omega
    exact fun _ p j=>by have := (w _ (by omega)).mp p;omega
  · have e : F a c Q+1=pop P (2*a+k a c) (3*a-1) := by
      unfold F
      rw [Gap.add _ (j:=3*a-1) (by omega) (by omega),pop0 (l:=3*a-1)
        (by intro z j t p;have :=(w _ (by omega)).mp p;omega),Nat.add_zero]
      exact popDrop (by omega) (by omega) f.zero (by
        intro z j r;rw [w _ (by omega)]
        exact ⟨fun q=>by rcases q with h|h;omega;exact ⟨h.2.2,by omega⟩,fun q=>.inr ⟨by omega,r,q.1⟩⟩)
    have :=f.tail;omega
  refine ⟨survives ((b _ (by omega) (by omega)).mpr (by omega)) (by omega) (by omega),?_⟩
  intro t l p;have := (b _ (by omega) (by omega)).mp p.1
  exact p.2 (.inl (by omega))


#print axioms Awning.lastB
end
end NearPass.Index
