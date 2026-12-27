import DuoPassOddSpace
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace Tides
open Islands Screen.DuoPass.FifthHigh
variable {l u r' : Nat}

def Turn (a c k n : Nat) (P : Board) : Prop :=
  ∃ x, 3*a+2<x ∧ x≤4*a ∧ P x ∧ Rough a c k n (cut a c P x) ∧ Islands.matched a k n (cut a c P x)

theorem Rough.idle (sz : Bounds a c k n) (h : Rough a c k n P) (x : Nat)
    (l : 3*a+2<x) (u : x≤4*a) (px : P x)
    (m : Islands.matched a k n (cut a c P x))
    (r : ∀ y, 4*a<y → P y → ¬D a c x y) : Turn a c k n P := by
  obtain ⟨i,b,t,e,w,m'⟩:=h.headX
  refine ⟨x,l,u,px,⟨h.take sz (by omega),⟨i,b,t,e,⟨w,r _ (by omega) w⟩,fun z l u g=>m' z l u g.1⟩,?_,?_⟩,m⟩
  · rw [popEq (Q:=P)]
    · exact h.left
    intro z l u;exact and_iff_left_of_imp (r z (by omega))
  rw [popEq (Q:=P)]
  · exact h.right
  intro z l u;exact and_iff_left_of_imp (r z (by omega))

theorem Rough.repair (sz : Bounds a c k n) (h : Rough a c k n P)
    (m : ¬Islands.matched a k n P) : Turn a c k n P := by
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

theorem Rough.hold (sz : Bounds a c k n) (_h : Rough a c k n P)
    (m : Islands.matched a k n P) (x : Nat) (l : 3*a+2<x) (u : x<3*a+k+n)
    (g : P (4*a+k+n) → ¬D a c x (4*a+k+n)) : Islands.matched a k n (cut a c P x) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  rcases m with m|m
  · exact .inl ⟨fun q=>⟨m.mp q.1,by unfold D;omega⟩,fun q=>⟨m.mpr q.1,by unfold D;omega⟩⟩
  exact .inr ⟨m,g m⟩

theorem Rough.sole (sz : Bounds a c k n) (h : Rough a c k n P)
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (m : Islands.matched a k n P) (t : Nat) (l : 1≤t) (u : t≤n) (p : P (4*a+k+t))
    (il : 2≤i) (iu : i≤n) (ie : i%2=1) (ip : P (4*a+i))
    (lo : ∀ z, 4*a+2≤z → z≤4*a+n → P z → z=4*a+i)
    (hi : ∀ z, 4*a+k+1≤z → z<5*a → P z → z=4*a+k+t) :
    Turn a c k n P := by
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

#print axioms Rough.sole
#print axioms Rough.repair
theorem Rough.reloadX (sz : Bounds a c k n) (h : Rough a c k n P)
    (m : Islands.matched a k n P) (l : 2≤i) (u : i≤n) (e : i%2=1) (p : P (4*a+i))
    (g : ∀ r, 2≤r → r<i → ¬P (4*a+r))
    (v : ∃ z, 4*a+i<z ∧ z≤4*a+n ∧ P z) : Turn a c k n P := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  obtain ⟨z,l',u',q⟩:=v
  have b:=monoPop (l:=4*a+i+1) P (by omega : z+1≤4*a+n+1)
  rw [grow _ (by omega),bit1 q] at b
  obtain ⟨t,lo,hi,r,w⟩:=popMin (show pop P (4*a+i+1) (4*a+n+1)≠0 by omega)
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show 4*a≤t by omega)
  have qj : P (3*a+j) := down sz h.f r (by omega) (by unfold D;omega)
  obtain ⟨f,b,d,no⟩:=h.gap
  have jf : j<f := Nat.lt_of_not_ge (fun y=>no (down sz h.f r (by omega) (by unfold D;omega)))
  have keep : cut a c P (3*a+j) (4*a+i) := ⟨p,by unfold D;omega⟩
  refine ⟨3*a+j,by omega,by omega,qj,⟨h.take sz (by omega),⟨i,l,u,e,keep,fun r l u p=>g _ l u p.1⟩,
    ?_,?_⟩,h.hold sz m _ (by omega) (by omega) (fun _=>by unfold D;omega)⟩
  · rw [popSingle (by omega) (by omega) keep]
    intro x b t v
    obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le (show 4*a≤x by omega)
    have h' := v.2;unfold D at h'
    by_cases l : d<i
    · exact False.elim (g d (by omega) l v.1)
    by_cases u : i<d
    · exact False.elim (w _ (by omega) (by omega) v.1)
    omega
  rw [popEq (Q:=P)]
  · exact h.right
  intro y l u
  apply and_iff_left_of_imp; intro p
  obtain ⟨f,b,d,no⟩:=h.gap
  have jf : j<f := Nat.lt_of_not_ge (fun y=>no (down sz h.f r (by omega) (by unfold D;omega)))
  exact fun c' => by unfold D at c';exact no (down sz h.f p (by omega) (by unfold D;omega))

theorem Rough.reloadY (sz : Bounds a c k n) (h : Rough a c k n P)
    (m : Islands.matched a k n P) (l : 1≤t) (u : t≤n) (p : P (4*a+k+t))
    (g : ∀ z, 4*a+k+t<z → z<5*a → ¬P z)
    (v : ∃ z, 4*a+k+1≤z ∧ z<4*a+k+t ∧ P z) : Turn a c k n P := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  obtain ⟨z,l',u',q⟩:=v
  obtain ⟨f,b,d,no⟩:=h.gap
  have z' : 4*a+k+f<z := Nat.lt_of_not_ge (fun y=>no (down sz h.f q (by omega) (by unfold D;omega)))
  have qj : P (3*a+(t-1)) := down sz h.f q (by omega) (by unfold D;omega)
  have keep : cut a c P (3*a+(t-1)) (4*a+k+t) := ⟨p,by unfold D;omega⟩
  have eq (y) (l : 4*a+2≤y) (u : y≤4*a+n) : cut a c P (3*a+(t-1)) y ↔ P y := by
    apply and_iff_left_of_imp;intro r v
    unfold D at v
    exact no (down sz h.f r (by omega) (by unfold D;omega))
  obtain ⟨i,b',t',e,w,m'⟩:=h.headX
  refine ⟨3*a+(t-1),by omega,by omega,qj,⟨h.take sz (by omega),
    ⟨i,b',t',e,(eq _ (by omega) (by omega)).mpr w,fun z l u p=>m' _ l u p.1⟩,
    ?_,?_⟩,h.hold sz m _ (by omega) (by omega) (fun _=>by unfold D;omega)⟩
  · rw [popEq (Q:=P) (by intro z l u;exact eq z l (by omega))];exact h.left
  rw [popSingle (by omega) (by omega) keep]
  intro x b ux v
  have h' := v.2;unfold D at h'
  by_cases y : 4*a+k+t < x
  · exact False.elim (g _ y ux v.1)
  omega

theorem Rough.play (sz : Bounds a c k n) (h : Rough a c k n P)
    (d : pop (CrestPass.hole a P) 1 (a+1)%2=0) : Turn a c k n P := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  by_cases m : Islands.matched a k n P
  · obtain ⟨i,l,u,e,p,g⟩:=h.headX
    by_cases v : ∃ z, 4*a+i<z ∧ z≤4*a+n ∧ P z
    · exact h.reloadX sz m l u e p g v
    obtain ⟨y,b,s,q,w⟩:=greatest (show pop P (4*a+k+1) (5*a)≠0 by have :=h.right;omega)
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show 4*a+k≤y by omega)
    by_cases r : ∃ z, 4*a+k+1≤z ∧ z<4*a+k+j ∧ P z
    · exact h.reloadY sz m (by omega) (by omega) q w r
    refine h.sole sz d m j (by omega) (by omega) q l u e p ?_ ?_
    · intro z b d q
      obtain ⟨k,rfl⟩:=Nat.exists_eq_add_of_le (show 4*a≤z by omega)
      by_cases b : k<i
      · exact False.elim (g k (by omega) b q)
      exact Nat.le_antisymm (Nat.le_of_not_gt (fun t=>v ⟨_,t,d,q⟩)) (by omega)
    intro z b d q
    exact Nat.le_antisymm (Nat.le_of_not_gt (fun t=>w z t d q)) (Nat.le_of_not_gt (fun t=>r ⟨_,b,t,q⟩))
  exact h.repair sz m

#print axioms Rough.play
theorem Rough.after (sz : Bounds a c k n) (h : Rough a c k n P)
    (l : 3*a+1<x) (u' : x≤4*a)
    (e : pop (cut a c P x) (4*a+2) (4*a+n+1)%2=1)
    (g : pop (cut a c P x) (4*a+k+1) (5*a)%2=1) :
    3*a+2<x ∧ Rough a c k n (cut a c P x) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  obtain ⟨i,b,t,u,p,q⟩:=h.headX
  obtain ⟨y,lo,hi,r⟩:=popPoint (show pop (cut a c P x) (4*a+2) (4*a+n+1)≠0 by omega)
  have k : 4*a+i≤y := by
    obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤y)
    have : i≤z := Nat.le_of_not_gt (fun t=>q z (by omega) t r.1)
    omega
  have :=r.2;unfold D at this
  exact ⟨by omega,⟨h.take sz l,⟨i,b,t,u,⟨p,by unfold D;omega⟩,fun _ l u p=>q _ l u p.1⟩,e,g⟩⟩


end Tides
end
end Screen.Coast.Narrow
