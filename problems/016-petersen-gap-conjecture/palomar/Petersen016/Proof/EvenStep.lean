module

public import Petersen016.Proof.Physical

@[expose] public section

namespace PetersenGap

/-- An even step forces an odd cycle consisting of outer edges, two spokes and one inner edge. -/
theorem evenStep_noTwo {n k q : ℕ} (hk : 0<k) (hn : 2*k<n) (he : Even k) (hq : q≤2) :
    ¬ HasGapLabeling (petersen n k) q := by
  rintro ⟨l,g,ranges,proper⟩
  have bound (v : Vertex n) : g v ≤ 1 := by
    obtain ⟨a,b,_,_,hab⟩ := (ranges v).1
    change g v = (l a).val - (l b).val at hab
    have := (l a).isLt
    omega
  let _ : NeZero n := ⟨by omega⟩
  have nz (i : ℕ) (hi : 0 < i) (hs : i < n) : (i : ZMod n) ≠ 0 := by
    intro h
    have hh := congrArg ZMod.val h
    simp [ZMod.val_natCast,Nat.mod_eq_of_lt hs,Nat.ne_of_gt hi] at hh
  have h1 : (1 : ZMod n) ≠ 0 := by exact_mod_cast nz 1 (by omega) (by omega)
  have out (z : ZMod n) : (petersen n k).Adj (z,false) (z+1,false) := by
    change z ≠ z+1 ∧ (_ ∨ _)
    exact ⟨by simpa using h1, Or.inr rfl⟩
  have spoke (z : ZMod n) : (petersen n k).Adj (z,false) (z,true) := by rfl
  have inn : (petersen n k).Adj (0,true) ((k : ZMod n),true) := by
    change (0 : ZMod n) ≠ k ∧ ((k : ZMod n) = 0-k ∨ (k : ZMod n) = 0+k)
    exact ⟨(nz k hk (by omega)).symm, Or.inr (zero_add _).symm⟩
  have two (z : ZMod n) : g (z+1+1,false) = g (z,false) := by
    have := proper _ _ (out z)
    have := proper _ _ (out (z+1))
    have := bound (z,false)
    have := bound (z+1,false)
    have := bound (z+1+1,false)
    omega
  have same (s : ℕ) : g (((2*s : ℕ) : ZMod n),false) = g (0,false) := by
    induction s with
    | zero => simp
    | succ s ih =>
      rw [Nat.mul_succ,Nat.cast_add,Nat.cast_ofNat,show (2 : ZMod n)=1+1 by norm_num,← add_assoc,two,ih]
  obtain ⟨s, hs⟩ := he
  have ho : g ((k : ZMod n),false) = g (0,false) := by
    rw [show k=2*s by omega]
    exact same s
  have := proper _ _ (spoke 0)
  have := proper _ _ (spoke (k:ZMod n))
  have := proper _ _ inn
  have := bound (0,false)
  have := bound (0,true)
  have := bound ((k:ZMod n),true)
  omega

end PetersenGap
