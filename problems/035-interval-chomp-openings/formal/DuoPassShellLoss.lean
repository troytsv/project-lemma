import DuoPassShellOdd
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace Shore
variable {l u d m : Nat}

namespace Shell
def Good (a k n t : Nat) (P : Board) :=
   3≤t → P (4*a) → ¬P (3*a+(k+n)) → P (3*a+(k+(n-1)))

def Guard (a c k n : Nat) : Prop :=
  ∀ {P : Board} {t : Nat}, Room a c (3*a) P → P (3*a) → ¬P (3*a+1) →
  (∀ j, 2≤j → j≤k+2 → P (3*a+j)) → pop (CrestPass.hole a P) 1 (a+1)%2=1 →
  2≤t → t≤n → P (4*a+k+t) → (∀ z, P z → 4*a<z → z=4*a+k+t) → Good a k n t P → ¬Loss a c off P

theorem loss (s : Bounds a c k n) (guard : Guard a c k n)
    (h : Shell a c k n r t P) (good : Good a k n t P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  induction eq : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind m ih =>
    have :=h.tl;have :=h.tu;have :=h.xl;have :=h.xu
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,w⟩
    by_cases v : x≤3*a
    · exact allLow s h.f h.q0 h.q1 (h.q _ (by omega)) x v ⟨p,w⟩
    by_cases u : 4*a<x
    · rcases h.cap _ p with b|b|b
      · omega
      · exact (h.wide s p b.1 b.2).reject ⟨p,w⟩
      subst x
      exact ((h.wide s h.xp (by omega) (by omega)).flip (by unfold D;omega)).reject ⟨p,w⟩
    by_cases j : x=3*a+1
    · subst x
      have :=h.d;have :=toggle (a:=a) (by omega) (by omega) p c
      refine guard ⟨h.f.toReady.keep s.toSize (by omega),fun _ l u=>⟨h.f.haveAt _ l u,by unfold D;omega⟩⟩
        ⟨h.q0,by unfold D;omega⟩ (fun v=>v.2 (.inl rfl)) (fun j l u=>⟨h.q _ (by omega),by unfold D;omega⟩)
        (by omega) h.tl h.tu ⟨h.yp,by unfold D;omega⟩ ?_ ?_ w
      · intro z q l;have :=h.cap _ q.1;have :=q.2;unfold D at this;omega
      exact fun l z q=>⟨good l z.1 (fun g=>q ⟨g,by unfold D;omega⟩),by unfold D;omega⟩
    by_cases i : x≤3*a+k+t
    · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
      exact h.index s (by omega) (by omega) ⟨p,w⟩
    by_cases z : ∃ y, 3*a+k+t<y ∧ y≤4*a ∧ P y ∧ y≠x
    case neg =>
      exact h.finalPair s (by omega) (by omega) p
        (fun _ l u q=>Classical.byContradiction (fun v=>z ⟨_,l,u,q,v⟩)) ⟨p,w⟩
    obtain ⟨y,b,d,q,b',a0⟩ : ∃ y, 3*a+k+t<y ∧ y≤4*a ∧ P y ∧ y≠x ∧ (P (4*a) → x=4*a ∨ y=4*a) := by
      by_cases e : P (4*a) ∧ x≠4*a
      · exact ⟨4*a,by omega,by omega,e.1,Ne.symm e.2,fun _=>.inr rfl⟩
      obtain ⟨y,b,d,q,b'⟩:=z
      exact ⟨y,b,d,q,b',fun g=>.inl (Classical.byContradiction (fun h=>e ⟨g,h⟩))⟩
    let R:=duo a c P x y
    have low (z) (u : z≤3*a+k+t) (p : P z) : R z :=
      ⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩
    have mid (z) (l : 4*a+2≤z) (u : z≤4*a+k+t) : R z ↔ P z :=
      ⟨fun p=>p.1.1,fun p=>⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩
    have dec := size_down (Q:=R) (fun _ p=>p.1.1) p
      (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
    apply (recursion.mp w).2
    refine ⟨y,⟨q,by unfold D;omega⟩,ih _ (eq ▸ dec) (P:=R) ?_ ?_ rfl⟩
    case refine_2 =>
      intro _ g _;rcases a0 g.1.1 with e|e
      · exact False.elim (g.1.2 (.inl e))
      exact False.elim (g.2 (.inl e))
    refine ⟨CrestPass.kept s.toSize h.f (by omega) (by omega),fun j l=>low _ (by omega) (h.q _ l),
      two (by omega) (by omega) (by omega) (by omega) p q (by omega) h.d c,
      fun _ p=>h.cap _ p.1.1,h.xl,h.xu,h.even,(mid _ (by omega) (by omega)).mpr h.xp,
      fun _ l u p=>h.minX _ l u p.1.1,h.tl,h.tu,h.sep,(mid _ (by omega) (by omega)).mpr h.yp,?_⟩
    rw [popEq (Q:=P) (by intro z l u;exact mid z l (by omega))]
    exact h.left
#print axioms loss
end Shell

end Shore
end
end Screen.Coast.Narrow
