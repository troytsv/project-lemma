import NearLineMiddlePassIndexPlay
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


inductive Flag | z | y | x | o | p
  deriving DecidableEq
open Flag

def atPoint (a c : Nat) : Flag → Nat
  | .z=>3*a-3 | .y=>3*a-2 | .x=>3*a-1 | .o=>3*a | .p=>3*a+(c-2)
def on (n : Nat) : Flag → Bool
  | .z=>decide (n%2=1) | .y=>decide (n/2%2=1) | .x=>decide (n/4%2=1)
  | .o=>decide (n/8%2=1) | .p=>decide (n/16%2=1)

theorem atBound (s : Size a c) (b : Flag) :
    3*a-3≤atPoint a c b ∧ atPoint a c b≤3*a+(c-2) ∧ OptionalAt a c (atPoint a c b) := by
  have := s.width;have := s.offset
  cases b <;> simp [atPoint,OptionalAt] <;> omega

theorem stampIff : Stamp a c P n ↔ ∀ b, P (atPoint a c b) ↔ on n b := by
  unfold Stamp
  constructor
  · intro g b;cases b <;> simp only [atPoint,on,decide_eq_true_eq] <;> exact (by first
      | exact g.1 | exact g.2.1 | exact g.2.2.1 | exact g.2.2.2.1 | exact g.2.2.2.2)
  intro g
  exact ⟨by simpa [atPoint,on] using g .z,by simpa [atPoint,on] using g .y,
    by simpa [atPoint,on] using g .x,by simpa [atPoint,on] using g .o,by simpa [atPoint,on] using g .p⟩

def cleared (n m : Nat) (b : Flag) : Bool :=
  [Flag.z,Flag.y,Flag.x,Flag.o,Flag.p].all (fun d=>on m d == (on n d && decide (b≠d)))

theorem Stamp.after (s : Size a c) (f : Stamp a c P n) (b : Flag) (u : cleared n m b) :
    Stamp a c (cut a c P (atPoint a c b)) m := by
  have := s.width;have := s.offset
  apply stampIff.mpr
  intro d
  have eq : (on m d == (on n d && decide (b≠d))) := (List.all_eq_true.mp u) d (by cases d <;> simp)
  have h := stampIff.mp f d
  rw [cut,h,beq_iff_eq.mp eq,Bool.and_eq_true,decide_eq_true_eq]
  apply and_congr_right;intro _
  cases b <;> cases d <;> simp [atPoint,D] <;> omega

theorem Stamp.has (f : Stamp a c P n) (b : Flag) (h : on n b) : P (atPoint a c b) :=
  (stampIff.mp f b).mpr h

theorem Stamp.not (f : Stamp a c P n) (b : Flag) (h : on n b=false) : ¬P (atPoint a c b) :=
  fun p=>Bool.false_ne_true (h ▸ (stampIff.mp f b).mp p)

#print axioms Stamp.after

end
end NearPass.Index
