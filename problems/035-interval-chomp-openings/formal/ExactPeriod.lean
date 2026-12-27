import LongLengths
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
open Blocks

def pattern (a m n : Nat) := (n≤2*a-m ∧ n%2=0) ∨ (2*a<n ∧ n%2=1)
def repeats (a c b : Nat) := ∀ n, Loss a c off (seg (b+n)) ↔ Loss a c off (seg n)

theorem beforeWall (s : Params a c r m) (u : n<wall a m) :
    Loss a c off (seg n) ↔ pattern a m n := by
  have := s.length; have := s.size; have := s.away
  unfold wall at u
  unfold pattern
  by_cases k : n≤a+r
  · rw [shortSeg s k]; omega
  by_cases v : n≤2*a
  · exact iff_of_false (gapSeg s (by omega) v) (by omega)
  obtain ⟨t,rfl⟩ : ∃ t,n=2*a+t := ⟨n-2*a,by omega⟩
  by_cases z : t%2=0
  · exact iff_of_false (fun g => (recursion.mp g).2 ⟨_,longEven s (by omega) z⟩) (by omega)
  exact iff_of_true (longOdd s (by omega) (by omega)) (by omega)

theorem byLength (s : Params a c r m) (z : 6≤m) (n) :
    Loss a c off (seg n) ↔ pattern a m (n%wall a m) := by
  have p : 0<wall a m := by unfold wall; omega
  rw [lengths (quiet s z),beforeWall s (Nat.mod_lt _ p)]

theorem minimal (s : Params a c r m) (z : 6≤m) (k : b<wall a m)
    (f : repeats a c b) : b=0 := by
  have := s.length; have := s.em; have := s.away
  have v : 2*a<wall a m := by unfold wall; omega
  have p := (f 0).mpr ((beforeWall s (by omega : 0<wall a m)).mpr (by unfold pattern; omega))
  rw [Nat.add_zero,beforeWall s k] at p
  rcases p with ⟨p,t⟩|⟨p,t⟩
  · by_cases e : b=0
    · exact e
    have e1 : 2*a-m-b+2<wall a m := by omega
    have e2 := (f (2*a-m-b+2)).mpr ((beforeWall s e1).mpr (by unfold pattern; omega))
    rw [beforeWall s (by omega)] at e2
    unfold pattern at e2; omega
  have e0 : wall a m%2=1 := by unfold wall; omega
  have bd : wall a m=2*a+m-3 := rfl
  have e1 : 2*a+1<wall a m := by omega
  have e2 := (f (2*a+1)).mpr ((beforeWall s e1).mpr (by unfold pattern; omega))
  rw [show b+(2*a+1)=wall a m+(b+2*a+1-wall a m) by omega,
    segment (quiet s z),beforeWall s (by omega)] at e2
  unfold pattern at e2; omega

theorem periods (s : Params a c r m) (z : 6≤m) (b) :
    repeats a c b ↔ wall a m ∣ b := by
  have p : 0<wall a m := by unfold wall; omega
  constructor
  · intro f
    apply Nat.dvd_of_mod_eq_zero
    apply minimal s z (Nat.mod_lt _ p)
    intro n
    rw [byLength s z,Nat.mod_add_mod,←byLength s z]
    exact f n
  intro f n
  rw [byLength s z,byLength s z,Nat.add_mod,Nat.mod_eq_zero_of_dvd f,Nat.zero_add,Nat.mod_mod]

theorem quiets (s : Params a c r m) (z : 6≤m) (b) :
    Silent a c allPts b ↔ wall a m ∣ b := by
  constructor
  · intro w; exact (periods s z b).mp (segment w)
  intro d
  rw [divide (quiet s z),Nat.mod_eq_zero_of_dvd d]
  intro P h x u; omega
#print axioms byLength
#print axioms periods
#print axioms quiets
end
end Layers
