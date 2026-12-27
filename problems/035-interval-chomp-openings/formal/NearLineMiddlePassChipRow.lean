import NearLineMiddlePassChipOne
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

variable {tip : Bool}

def EarlyLaw (a c : Nat) := ∀ {i n t tip P b}, Chip a c i n t tip P →
  (P (3*a) → ¬Inner c t) → 2≤b → b<c-2 → b%2=0 → Quiet a c P (a+b)

def LowDLaw (a c i n t : Nat) (tip : Bool) := ∀ {P}, Chip a c i n t tip P →
  ∀ x, 0<x → x<c-2 → Quiet a c P (3*a+x)

theorem Chip.complete (s : Size a c) (el : EarlyLaw a c) (f : Chip a c i n t tip P)
    (pin : on n .p=false) (nz : P (3*a-3) → k a c<i) (c0 : P (3*a) → ¬Inner c t)
    (mid : ¬P (3*a-1) → Quiet a c P (a+(c-2)))
    (first : ¬P (3*a) → Quiet a c P (2*a+1))
    (next : t+1<c-2 → t%2=0 → Quiet a c P (2*a+(t+1)))
    (endC : ∀ z, 3*a-3≤z → z≤3*a → Quiet a c P z)
    (low : ∀ x, 0<x → x<c-2 → Quiet a c P (3*a+x))
    (top : tip → Quiet a c P (4*a-5)) :
    Loss a c off P := by
  have := s.width;have := s.offset;have := f.hi
  have u : ¬P (3*a+(c-2)) := f.stamp.not .p pin
  apply recursion.mpr; refine ⟨id,?_⟩
  rintro ⟨x,w⟩
  by_cases l : x<2*a
  · exact f.noB s (fun _ j h d=>el f c0 j h d) mid
      (fun _ j h d=>f.flank s u j h d) (lastAny s f.toCore f.limit nz) l w
  by_cases b : x<3*a-3
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
    have ne := (f.fullC _ (by omega) b).mp w.1
    by_cases r : j<c-2
    · by_cases d : j%2=0 ∨ P (3*a+(j-1))
      · exact f.shallow s r d w
      by_cases h : j=1
      · subst j;exact first (fun p=>d (.inr (by simpa using p))) w
      have j₁ : j%2≠0 := fun p=>d (.inl p)
      have j₂ : 3*a+(j-1)=3*a+t :=
        Classical.byContradiction fun p=>d (.inr ((f.gap _ (by omega) (by omega)).mpr p))
      rw [show j=t+1 by omega] at w
      exact next (by omega) (by omega) w
    obtain ⟨_,p⟩ := f.cReply s (by omega : c-2≤j) (by omega) (by omega)
    exact refute p.2 w
  by_cases j : x≤3*a
  · exact endC x (by omega) j w
  obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le (show 3*a≤x by omega)
  by_cases r : d<c-2
  · exact low d (by omega) r w
  by_cases h : d=c-2
  · subst d;exact u w.1
  have := f.noD s w.1 (by omega) (f.limit _ w.1)
  by_cases y : 3*a+d=4*a-5
  · rw [y] at w;exact top ((f.top (by omega)).mp w.1) w
  obtain ⟨_,m⟩ := f.dReply s (by omega : c-1≤d) (by omega) (by omega)
  exact refute m.2 w

theorem Chip.zeroReply (s : Size a c) (f : Chip a c i 8 t false P)
    (u : x<c-2) (q : P (3*a+x)) :
    pair a c P (a+(c-2)) (3*a+x) := by
  have := s.width;have := s.offset;have := s.even;have := f.pos;have := f.edge
  apply f.stepD s (by omega) (by omega) (by omega) (fun _=>f.stamp.not .x rfl)
    (by omega) u q
  refine .inl ⟨u,?_,.inl rfl⟩
  unfold LowParity
  have h := cutCount (l:=3*a) (r:=3*a+(c-2)) (x:=3*a+t) (P:=P)
    (by omega) (by omega) (by
      intro z j h;by_cases e : z=3*a
      · subst z;exact iff_of_true (f.stamp.has .o rfl) (by omega)
      exact f.gap _ (by omega) h)
  rw [show 3*a+(c-2-(c-1))=3*a by omega]
  omega

theorem zero (s : Size a c) (el : EarlyLaw a c) (sw : Hinge.GuardedLaw a c)
    (h : ¬Inner c t) : ChipLaw a c i 8 t false := by
  have := s.width;have := s.offset
  intro P f
  have n : ¬P (3*a-3) := f.stamp.not .z rfl
  have y : ¬P (3*a-2) := f.stamp.not .y rfl
  have u : ¬P (3*a-1) := f.stamp.not .x rfl
  have g : P (3*a) := f.stamp.has .o rfl
  have z := f.zeroReply s (by omega : 0<c-2) (by simpa using g)
  refine f.complete s el rfl (fun p=>False.elim (n p)) (fun _=>h)
    (fun _=>refute z.1) (fun p=>False.elim (p g))
    (f.dense s sw g n (iff_of_false y u))
    (exactEnds s (fun p=>n p.1) (fun p=>y p.1) (fun p=>u p.1) (refute z.2))
    (fun _ _ r p=>refute (f.zeroReply s r p.1).2 p) (fun e=>False.elim (Bool.false_ne_true e))

#print axioms zero


end
end NearPass.Index
