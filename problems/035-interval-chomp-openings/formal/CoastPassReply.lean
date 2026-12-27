import CoastPassNeutral
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
namespace Islands
variable {l u r' : Nat}

def Reply (a c k n : Nat) (P : Board) : Prop :=
  ∃ x, 3*a+2<x ∧ x≤4*a ∧ P x ∧ Odd a c k n (cut a c P x) ∧ matched a k n (cut a c P x)

theorem Odd.idle (sz : Bounds a c k n) (h : Odd a c k n P) (x : Nat)
    (l : 3*a+2<x) (u : x≤4*a) (px : P x)
    (m : matched a k n (cut a c P x))
    (r : ∀ y, 4*a<y → P y → ¬D a c x y) : Reply a c k n P := by
  obtain ⟨i,b,t,e,w,m'⟩:=h.headX
  refine ⟨x,l,u,px,⟨h.take sz (by omega),⟨i,b,t,e,⟨w,r _ (by omega) w⟩,fun z l u g=>m' z l u g.1⟩,?_,?_⟩,m⟩
  · rw [popEq (Q:=P)]
    · exact h.left
    intro z l u;exact and_iff_left_of_imp (r z (by omega))
  rw [popEq (Q:=P)]
  · exact h.right
  intro z l u;exact and_iff_left_of_imp (r z (by omega))

theorem Odd.repair (sz : Bounds a c k n) (h : Odd a c k n P)
    (m : ¬matched a k n P) : Reply a c k n P := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  have no : ¬P (4*a+k+n) := fun g=>m (.inr g)
  have ne : ¬(P (4*a) ↔ P (3*a+k+n)) := fun g=>m (.inl g)
  by_cases b : P (4*a)
  · apply h.idle sz (4*a) (by omega) (by omega) b
    · exact .inl (iff_of_false (fun v=>v.2 (.inl rfl)) (fun v=>ne (iff_of_true b v.1)))
    intro y l p;have :=h.cap _ p;unfold segment at this;unfold D;omega
  have q : P (3*a+k+n) := Classical.byContradiction (fun t=>ne (iff_of_false b t))
  apply h.idle sz _ (by omega) (by omega) q
  · exact .inl (iff_of_false (fun v=>b v.1) (fun v=>v.2 (.inl rfl)))
  intro y l p
  have y' : y≠4*a+k+n := fun g=>no (g ▸ p)
  have :=h.cap _ p;unfold segment at this;unfold D;omega

theorem Odd.hold (sz : Bounds a c k n) (_h : Odd a c k n P)
    (m : matched a k n P) (x : Nat) (l : 3*a+2<x) (u : x<3*a+k+n)
    (g : P (4*a+k+n) → ¬D a c x (4*a+k+n)) : matched a k n (cut a c P x) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  rcases m with m|m
  · exact .inl ⟨fun q=>⟨m.mp q.1,by unfold D;omega⟩,fun q=>⟨m.mpr q.1,by unfold D;omega⟩⟩
  exact .inr ⟨m,g m⟩

theorem Odd.sole (sz : Bounds a c k n) (h : Odd a c k n P)
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=1)
    (m : matched a k n P) (t : Nat) (l : 1≤t) (u : t≤n) (p : P (4*a+k+t))
    (il : 2≤i) (iu : i≤n) (ie : i%2=0) (ip : P (4*a+i))
    (lo : ∀ z, 4*a+2≤z → z≤4*a+n → P z → z=4*a+i)
    (hi : ∀ z, 4*a+k+1≤z → z<5*a → P z → z=4*a+k+t) :
    Reply a c k n P := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  obtain ⟨r,b,q⟩:=h.vacant sz d il iu ie ip t l u p (by
    intro y;exact m.resolve_right (fun v=>by have :=hi _ (by omega) (by omega) v;omega))
  unfold place at b
  have g (y) (z : 4*a<y) (py : P y) : ¬D a c (3*a+r) y := by
    rcases h.cap y py with c|c|c
    · omega
    · have :=lo _ c.1 c.2 py;unfold D;omega
    have :=hi _ c.1 c.2 py;unfold D;omega
  refine h.idle sz _ (by omega) (by omega) q ?_ g
  by_cases e : t=n
  · subst t;exact .inr ⟨p,g _ (by omega) p⟩
  exact h.hold sz m _ (by omega) (by omega) (g _ (by omega))

#print axioms Odd.sole
#print axioms Odd.repair
end Islands
end
end Screen.Coast.Narrow
