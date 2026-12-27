import NearLineMiddleProtectedHingePlainSpec
namespace NearPass.Hinge
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

def Neutral (a c : Nat) (P : Board) := ∃ u,c-2≤u ∧ u≤2*(c-1) ∧ u%2=0 ∧
  pop P (a+(c-2)) (a+u)%2=0 ∧ pairs P (a+u) (a+2*(c-1)) ∧
  ∀ z, 3*a≤z → P z → 3*a+(u-c)≤z

def CutBurstLaw (a c : Nat) := ∀ {P r t}, Split a c r P → Neutral a c P →
  2≤t → t<r → t%2=0 → Anchor.far a c (cut a c P (a+t))%2=0 →
  (¬P (3*a-2) ∨ ∀ i,i<c-2 → P (a+i)) → ¬goodAt a c off P (a+t)

def GuardedSplit (a c r : Nat) (P : Board) := Split a c r P ∧ Neutral a c P
def GuardedLaw (a c : Nat) := ∀ {P r}, Split a c r P → Neutral a c P → Loss a c off P

theorem Neutral.paired (s : Size a c) (h : pairs P (a+(c-2)) (a+2*(c-1))) : Neutral a c P := by
  have := s.even
  exact ⟨c-2,by omega,by omega,by omega,by rw [pop0 (by intro z h v;omega)],h,by intros;omega⟩

theorem Neutral.empty (s : Size a c) (h : pop P (a+(c-2)) (a+2*(c-1))%2=0)
    (b : ∀ z,P z → z<3*a) : Neutral a c P := by
  have := s.even
  exact ⟨2*(c-1),by omega,by omega,by omega,h,by intro z h v;omega,
    fun z j p=>by have := b _ p;omega⟩
end
end NearPass.Hinge
