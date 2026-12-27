import ZeroPassLayerEnd
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

open ZeroRead

theorem pairedCore (s : Bounds a c k m) (g : ZeroRead.Layer a c k m P)
    (q1 : ¬P (3*a+1)) (same : P (4*a) ↔ P (3*a+(k+m)))
    (ym : ¬P (4*a+(k+m))) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  induction n : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind t ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,r⟩
    by_cases u : x≤3*a
    · exact g.floor s q1 same u ⟨p,r⟩
    by_cases b : 4*a<x
    · obtain ⟨y,q,f,low⟩:=g.above s b p
      have dec := size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (5*a) (g.cap x p b).2
      exact (Interval.recursion.mp r).2 ⟨y,q,ih _ (n ▸ dec) (P:=duo a c P x y) f
        (fun v=>q1 v.1.1) (by rw [low _ (by omega),low _ (by omega)];exact same)
        (fun v=>ym v.1.1) rfl⟩
    by_cases l : x<4*a-1
    · exact g.table s (by omega) (by omega) (.inr ⟨l,same⟩) ⟨p,r⟩
    have t : x=4*a ∨ x=3*a+(k+m) := by omega
    obtain ⟨y,d,v,q,w⟩ : ∃ y,4*a-1≤y ∧ y≤4*a ∧ P y ∧ x≠y := by
      rcases t with t|t
      · subst x;exact ⟨_,by omega,by omega,same.mp p,by omega⟩
      subst x;exact ⟨_,by omega,by omega,same.mpr p,by omega⟩
    have dec := size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
      (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
    refine (Interval.recursion.mp r).2 ⟨y,⟨q,by unfold D;omega⟩,
      ih _ (n ▸ dec) (P:=duo a c P x y) (g.ends s (by omega) (by omega) p d v q w ym)
        (fun z=>q1 z.1.1) ?_ (fun z=>ym z.1.1) rfl⟩
    rw [duo_eq,duo_eq]
    exact iff_of_false (fun p=>p.2 (by unfold Gone D;omega)) (fun p=>p.2 (by unfold Gone D;omega))

theorem paired (s : Screen.Coast.Bounds a c k m) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : ¬P (3*a+1))
    (mid : ∀ j,m<j → j≤k → P (3*a+j))
    (cap : ∀ x,P x → 4*a<x → 4*a+k<x ∧ x<5*a)
    (h : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (ev : pop P (4*a+k+1) (5*a)%2=0)
    (same : P (4*a) ↔ P (3*a+(k+m)))
    (ym : ¬P (4*a+(k+m))) : Loss a c off P :=
  pairedCore s ⟨f,q0,mid,cap,h,ev⟩ q1 same ym

#print axioms paired

end
end Screen.DuoPass.FifthHigh
