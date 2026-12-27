import ZeroPassPaired
namespace Screen.DuoPass.FifthHigh.ZeroRead
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

theorem Layer.one (s : Bounds a c k m) (g : Layer a c k m P)
    (q : P (3*a+1)) (gap : ∃ j,2≤j ∧ j≤m ∧ ¬P (3*a+j)) :
    ¬goodAt a c off P (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  by_cases p : P (4*a) ↔ P (3*a+(k+m))
  · exact g.table s (by omega) (by omega) (.inr ⟨by omega,p⟩)
  rintro ⟨_,w⟩
  let x :=3*a+1
  have r : 3*a<x := by unfold x;omega
  have z : x<4*a-1 := by unfold x;omega
  obtain ⟨i,u,v,b⟩:=gap
  have no : ¬P (4*a+k+1) := fun e=>b (below s g.f e (by unfold D;omega) (by omega))
  by_cases d : P (4*a+(k+m))
  · have hm : P (3*a+(k+m)) := below s g.f d (by unfold D;omega) (by omega)
    have a₀ : ¬P (4*a) := fun y=>p (iff_of_true y hm)
    have h:=Narrow.toggle r (by omega) q c
    have :=g.h
    refine strike (P:=cut a c P x) s
      ⟨g.f.toReady.keep s.toSize (by omega),
        fun _ l u=>⟨g.f.haveAt _ l u,by unfold D;omega⟩⟩
      ⟨g.q0,by unfold D;omega⟩ (fun p=>p.2 (.inl rfl))
      (fun j l u=>⟨g.mid _ l u,by unfold x D;omega⟩) ?_
      (by omega) ⟨d,by unfold D x;omega⟩ ⟨i,u,v,fun t=>b t.1⟩ w
    exact fun y p l=>g.cap _ p.1 (Nat.lt_of_le_of_ne l fun e=>a₀ (e.symm ▸ p.1))
  obtain ⟨y,l,o,f,mate⟩ :
      ∃ y,4*a-1≤y ∧ y≤4*a ∧ P y ∧ ∀ z,4*a-1≤z → z≤4*a → P z → z=y := by
    by_cases h : P (4*a)
    · have mm : ¬P (3*a+(k+m)):=fun r=>p (iff_of_true h r)
      exact ⟨_,by omega,by omega,h,fun z l u v=>Classical.byContradiction fun y=>
        mm (by rwa [show 3*a+(k+m)=z by omega])⟩
    have mm : P (3*a+(k+m)):=Classical.byContradiction fun r=>p (iff_of_false h r)
    exact ⟨_,by omega,by omega,mm,fun z l u v=>Classical.byContradiction fun y=>
      h (by rwa [show 4*a=z by omega])⟩
  let R:=duo a c P x y
  have gone (j) (l : 4*a-1≤j) (u : j≤4*a) : ¬R j :=
    fun b=>b.2 (by have :=mate _ l u b.1.1;unfold D;omega)
  refine (Interval.recursion.mp w).2 ⟨y,⟨f,by unfold D;omega⟩,paired (P:=R) s
    (holdDuo s g.f (by omega) (by omega)) ⟨⟨g.q0,by unfold D;omega⟩,by unfold D;omega⟩
    (fun p=>p.1.2 (.inl rfl)) (fun j l u=>⟨⟨g.mid _ l u,by unfold D x;omega⟩,by unfold D;omega⟩)
    (fun _ p l=>g.cap _ p.1.1 l) (Narrow.two r (by omega) (by omega) o q f (by omega) g.h c)
    ?_ (iff_of_false (gone _ (by omega) (by omega)) (gone _ (by omega) (by omega))) (fun p=>d p.1.1)⟩
  rw [popEq (Q:=P)]
  · exact g.ev
  intro z l u
  unfold R;rw [duo_eq]
  apply and_iff_left_of_imp
  intro b
  have u₁ : z≠4*a+k+1:=by rintro rfl;exact no b
  have u₂ : z≠4*a+(k+m):=by rintro rfl;exact d b
  unfold Gone x D;omega

#print axioms Layer.one

end
end Screen.DuoPass.FifthHigh.ZeroRead
