import CoastPassLagExit
namespace Screen.Coast.Narrow.Tandem
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
variable {u v w : Nat}

theorem Strip.loss (sz : Bounds a c k n) (h : Strip a c k n i j u v w P) : Loss a c off P := by
  induction t : count P (5*a+1) using Nat.strongRecOn generalizing P u v w with
  | ind m ih =>
    have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
    have :=h.ul;have :=h.un;have :=h.vn;have :=h.wn;have :=h.uo;have :=h.ve;have :=h.we
    have :=h.l;have :=h.m;have :=h.r;have :=h.o;have :=h.e
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,g⟩
    by_cases l : x≤3*a
    · exact allLow sz h.f h.q0 h.q1 (h.mid _ (by omega) (by omega)) x l ⟨p,g⟩
    by_cases b : x≤4*a
    · obtain ⟨r,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
      by_cases e : r≤2 ∨ w≤r+1 ∧ r≤k+v+1
      · exact h.center sz r (by omega) (by omega) p e ⟨p,g⟩
      obtain ⟨y,q,u',v',w',z⟩:=h.mate sz r (by omega) (by omega) p (by omega)
      have dec:=size_down (Q:=duo a c P (3*a+r) y) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a+1) (by omega)
      exact (recursion.mp g).2 ⟨y,q,ih _ (t ▸ dec) z rfl⟩
    apply (recursion.mp g).2
    rcases (h.topShape sz _ (by omega)).mp p with x'|x'
    · exact ⟨4*a+k+v+1,⟨(h.topShape sz _ (by omega)).mpr (by omega),by unfold D;omega⟩,
        h.cross sz _ _ x'.1 x'.2 (by omega) (by omega)⟩
    refine ⟨4*a+2,⟨(h.topShape sz _ (by omega)).mpr (by omega),by unfold D;omega⟩,?_⟩
    change Loss a c off (duo a c P x (4*a+2))
    rw [swapped];exact h.cross sz _ _ (by omega) (by omega) x'.1 x'.2

theorem debtTwo (sz : Bounds a c k n) (l : 2≤i) (u : i≤n) (d : 2≤j) (w : j≤n)
    (e : i≠j) (q : ∀ t, t<a → (P (3*a+t) ↔ t≠i ∧ t≠j))
    (g : P (4*a)) : pop (CrestPass.hole a P) 1 (a+1)%2=0 := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w
  have f (t) (l : t<a) : CrestPass.hole a P t ↔ t=i ∨ t=j := by
    unfold CrestPass.hole;rw [q t l];omega
  have z :=popDrop (Q:=fun z=>z=j) (by omega : 1≤i) (by omega : i<a)
    ((f _ (by omega)).mpr (.inl rfl)) (by intro z l u;rw [f _ u];omega)
  have h:=popDrop (P:=fun x=>x=j) (Q:=fun _=>False)
    (by omega : 1≤j) (by omega : j<a) rfl (by intro i l u;simp)
  rw [pop0 (by intro _ _ _;simp)] at h
  rw [grow _ (by omega),bit0 (show ¬CrestPass.hole a P a by
    unfold CrestPass.hole;rw [show 3*a+a=4*a by omega];exact fun p=>p g)]
  omega

#print axioms Strip.loss
#print axioms debtTwo
end
end Screen.Coast.Narrow.Tandem
