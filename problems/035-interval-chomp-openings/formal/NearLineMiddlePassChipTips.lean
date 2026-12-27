import NearLineMiddlePassChipShort
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem Chip.duet (s : Size a c) (f : Chip a c i n t false P)
    (b d : Flag) (p : on n b) (q : on n d)
    (l : cleared n m b) (r : cleared m h d) (w : atPoint a c b≤3*a)
    (u : atPoint a c d≤3*a) (e : atPoint a c b≠atPoint a c d) (v : ChipLaw a c i h t false) :
    pair a c P (atPoint a c b) (atPoint a c d) := by
  have := s.width;have := s.offset
  have := (atBound s b).1;have := (atBound s d).1
  exact both (f.stamp.has _ p) (f.stamp.has _ q) e (by omega) (by omega)
    (v ((f.flag s b (by intro z;subst b;simp [atPoint] at w;omega) l).flag s d
      (by intro z;subst d;simp [atPoint] at u;omega) r))

theorem Chip.trim (s : Size a c) (f : Chip a c (a-4) n t true P)
    (b : Flag) (p : on n b) (l : cleared n m b) (w : atPoint a c b≤3*a)
    (v : ChipLaw a c (a-4) m t false) :
    pair a c P (atPoint a c b) (4*a-5) := by
  have := s.width;have := s.offset
  have := (atBound s b).1
  exact both (f.stamp.has _ p) ((f.top rfl).mpr rfl) (by omega) (by omega) (by omega)
    (v ((f.flag s b (by intro z;subst b;simp [atPoint] at w;omega) l).dropT s))

def Lone (a c : Nat) := ∀ i t, ChipLaw a c i 4 t false

theorem fullTop (s : Size a c) (el : EarlyLaw a c) (x : Lone a c)
    (r : k a c+3≤i) (o : Inner c t) (law : LowDLaw a c i 7 t false) :
    ChipLaw a c i 7 t false := by
  have := s.width;have := s.offset
  intro P f
  have d : ¬P (3*a) := f.stamp.not .o rfl
  have z := f.duet (m:=6) s .z .y rfl rfl rfl rfl (by simp [atPoint]) (by simp [atPoint])
    (by simp [atPoint];omega) (x i t)
  refine f.complete s el rfl (by omega) (fun p=>False.elim (d p))
    (fun p=>False.elim (p (f.stamp.has .x rfl))) (fun _=>f.fullOne s r) (by have := o.1;omega)
    (exactEnds s (refute z.1) (refute z.2) (f.xPair s d) (fun w=>d w.1))
    (law f) (fun e=>False.elim (Bool.false_ne_true e))

theorem minusTop (s : Size a c) (el : EarlyLaw a c) (sw : Hinge.GuardedLaw a c)
    (x : Lone a c) (o : ¬Inner c t) (law : LowDLaw a c i 14 t false) :
    ChipLaw a c i 14 t false := by
  have := s.width;have := s.offset
  intro P f
  have d : P (3*a) := f.stamp.has .o rfl
  have z : ¬P (3*a-3) := f.stamp.not .z rfl
  have m := f.duet (m:=12) s .y .o rfl rfl rfl rfl (by simp [atPoint]) (by simp [atPoint])
    (by simp [atPoint];omega) (x i t)
  have w := f.duet (m:=12) s .y .x rfl rfl rfl rfl (by simp [atPoint]) (by simp [atPoint])
    (by simp [atPoint];omega) (zero (i:=i) s el sw o)
  exact f.complete s el rfl (fun p=>False.elim (z p)) (fun _=>o)
    (fun p=>False.elim (p (f.stamp.has .x rfl))) (fun p=>False.elim (p d))
    (f.dense s sw d z (iff_of_true (f.stamp.has .y rfl) (f.stamp.has .x rfl)))
    (exactEnds s (fun p=>z p.1) (refute m.1) (refute w.2) (refute m.2))
    (law f) (fun e=>False.elim (Bool.false_ne_true e))

#print axioms minusTop

end
end NearPass.Index
