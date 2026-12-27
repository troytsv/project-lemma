import WeftSpec
namespace Interval.Rotor.Weft
variable {A : Matrix} {a k i : Nat}
namespace Gate

def test (A:Matrix) (k a i:Nat) : Bool :=
  ((k == 1) && decide (a < i+6)) ||
  ((eval (tape A a) k (Start.word (model a) a k i) a 1 == 1) == (k*a+i == ordinary a))

def check (A:Matrix) (k:Nat) : Bool :=
  Verify.every (fun t=>
    let a:=22+2*t
    decide ((model a).last < k) || Verify.every (test A k a) a) 16

theorem opens (ok:check A k=true) : Opens A k := by
  rintro a ⟨⟨l,u,e⟩,_,v⟩ i hi g
  have b:=Verify.atEvery ok (show (a-22)/2<16 by omega)
  dsimp only at b
  rw [show 22+2*((a-22)/2)=a by omega] at b
  rcases (Bool.or_eq_true _ _).mp b with m|m
  · simp only [decide_eq_true_eq] at m;omega
  have f:=Verify.atEvery m hi
  simp only [test,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq] at f
  rcases f with w|w
  · omega
  rw [Bool.eq_iff_iff] at w
  simpa only [beq_iff_eq] using w

#print axioms opens
end Gate
end Interval.Rotor.Weft
