import NearLineMiddlePassChipTips
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem tipZ (s : Size a c) (el : EarlyLaw a c) (cl : CoverLaw a c) (x : Lone a c)
    (o : Inner c t) (law : LowDLaw a c (a-4) 5 t true) :
    ChipLaw a c (a-4) 5 t true := by
  have := s.width;have := s.offset
  intro P f
  have d : ¬P (3*a) := f.stamp.not .o rfl
  have z := f.trim s .z rfl rfl (by simp [atPoint]) (x _ t)
  exact f.complete s el rfl (by unfold k;omega) (fun p=>False.elim (d p))
    (fun p=>False.elim (p (f.stamp.has .x rfl))) (fun _=>f.ztOne s cl) (by have := o.1;omega)
    (exactEnds s (refute z.1) (fun p=>f.stamp.not .y rfl p.1) (f.xPair s d) (fun p=>d p.1))
    (law f) (fun _=>refute z.2)

theorem tipY (s : Size a c) (el : EarlyLaw a c) (br : Brief a c) (x : Lone a c)
    (law : LowDLaw a c (a-4) 6 t true) :
    ChipLaw a c (a-4) 6 t true := by
  have := s.width;have := s.offset
  intro P f
  have d : ¬P (3*a) := f.stamp.not .o rfl
  have n : ¬P (3*a-3) := f.stamp.not .z rfl
  have z := f.trim s .y rfl rfl (by simp [atPoint]) (x _ t)
  have top : ∀ {l}, k a c+l<a-4 → a-4=a-4 → P (3*a+(a-4)-1) := by
    intro _ _ _;rw [show 3*a+(a-4)-1=4*a-5 by omega];exact (f.top rfl).mpr rfl
  refine f.complete s el rfl (fun p=>False.elim (n p)) (fun p=>False.elim (d p))
    (fun p=>False.elim (p (f.stamp.has .x rfl))) ?_ ?_
    (exactEnds s (fun p=>n p.1) (refute z.1) (f.xPair s d) (fun p=>d p.1))
    (law f) (fun _=>refute z.2)
  · intro _;exact refute (f.pen s (pen s) (by omega : 1<c-3) rfl n top)
  intro u o
  by_cases v : t=c-4
  · subst t;rw [show c-4+1=c-3 by omega]
    exact f.shortEnd s br d
  exact refute (f.pen s (pen s) (by omega) (by omega) n top)

theorem tipX (s : Size a c) (el : EarlyLaw a c) (sw : Hinge.GuardedLaw a c) (x : Lone a c)
    (o : ¬Inner c t) (law : LowDLaw a c (a-4) 12 t true) :
    ChipLaw a c (a-4) 12 t true := by
  have := s.width;have := s.offset
  intro P f
  have d : P (3*a) := f.stamp.has .o rfl
  have n : ¬P (3*a-3) := f.stamp.not .z rfl
  have y : ¬P (3*a-2) := f.stamp.not .y rfl
  have m := f.trim s .o rfl rfl (by simp [atPoint]) (x _ t)
  have z := f.trim s .x rfl rfl (by simp [atPoint]) (zero s el sw o)
  refine f.complete s el rfl (fun p=>False.elim (n p)) (fun _=>o)
    (fun p=>False.elim (p (f.stamp.has .x rfl))) (fun p=>False.elim (p d)) ?_
    (exactEnds s (fun p=>n p.1) (fun p=>y p.1) (refute z.1) (refute m.1))
    (law f) (fun _=>refute m.2)
  intro u e
  by_cases v : t=c-4
  · rw [show t+1=c-3 by omega];exact smallEnd s f.toCore y n
  exact refute (f.pen s (pen s) (by omega) (by omega) n (by
    intro _ _;rw [show 3*a+(a-4)-1=4*a-5 by omega];exact (f.top rfl).mpr rfl))

structure DReplies (a c : Nat) : Prop where
  full : ∀ i t, k a c+3≤i → Inner c t → LowDLaw a c i 7 t false
  minus : ∀ i t, k a c+3≤i → ¬Inner c t → LowDLaw a c i 14 t false
  zt : ∀ t, Inner c t → LowDLaw a c (a-4) 5 t true
  yt : ∀ t, LowDLaw a c (a-4) 6 t true
  xt : ∀ t, ¬Inner c t → LowDLaw a c (a-4) 12 t true

theorem chips (s : Size a c) (sw : Hinge.GuardedLaw a c) (cl : CoverLaw a c)
    (el : EarlyLaw a c) (br : Brief a c) (fr : FringeLaw a c)
    (dl : DoubleLaw a c) (r : DReplies a c) : Chips a c := by
  have x : Lone a c := fun _ _=>lone s el br fr dl
  exact ⟨x,fun _ _ l o=>fullTop s el x l o (r.full _ _ l o),
    fun _ _ l o=>minusTop s el sw x o (r.minus _ _ l o),
    fun _ o=>tipZ s el cl x o (r.zt _ o),fun _=>tipY s el br x (r.yt _),
    fun _ o=>tipX s el sw x o (r.xt _ o)⟩

#print axioms chips

end
end NearPass.Index
