module

public import Lemma034.PanelSpread

@[expose] public section

namespace Chomp.Fence
open Numbers Series Fan Exchange Box Spikes Actual
variable {S U V A B P Q E F W H : Pool} {m N x y p q i j k z t h : Nat}
variable {D R : Bool → Pool} {b : Bool} {l : List Nat}

theorem robust (z : Spread S m N t D) : Robust S m N t D := by
  intro x a l u d H weight b r small
  obtain ⟨n,f,g,w,c,q⟩ := z x a l u d b
  let v := fun i j => spill S m S i ∧ diffAt S f g i j
  have bd (i : Nat) (hi : i<N) (_p : H i) : num n (v i) ≤ 3 := by
    by_cases e : spill S m S i
    · simpa only [v,e,true_and] using q i hi e
    simp only [v,e,false_and,num,Box.miss,not_false_eq_true,uniform,Nat.mul_zero]
    omega
  obtain ⟨j,h,luck⟩ := unused n w bd weight
  obtain ⟨f1,f2,f3,g1,g2,g3,ne⟩ := c j h
  have e : num N (fun i => rest S m x l none (f j) i ∧ H i) =
      num N (fun i => rest S m x l none (g j) i ∧ H i) := by
    apply counted
    intro i hi
    have same (s : spill S m S i) (hidden : H i) :
        above S (f j) i ↔ above S (g j) i :=
      Classical.byContradiction fun t => luck i hi hidden ⟨s,t⟩
    exact ⟨fun z => ⟨⟨z.1.1,fun y => z.1.2 ((same z.1.1.1 z.2).mpr y)⟩,z.2⟩,
      fun z => ⟨⟨z.1.1,fun y => z.1.2 ((same z.1.1.1 z.2).mp y)⟩,z.2⟩⟩
  have := thin S m N x (f j) l H
  have := thin S m N x (g j) l H
  by_cases hit : num N (rest S m x l H (f j))%2=r
  · exact ⟨_,f1,f2,f3,hit⟩
  exact ⟨_,g1,g2,g3,by omega⟩

end Chomp.Fence
