import CoastPassLedgeBand
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Ledge
open Narrow Strand


structure Frame (a c k n r i:Nat) (P:Board) : Prop extends Band a n r i P where
  f:Room a c (3*a) P
  q0:P (3*a)
  q:P (3*a+1)
  d:Narrow.even a P
  mid:∀ j,n<j → j<k+n → P (3*a+j)
  last:¬P (3*a+n)
  tip:P (4*a) ↔ ¬P (3*a+(k+n))
  pin:P (3*a+r)
  edge:r≠i → P (4*a)
  pair:∀ j,1≤j → j<n-1 → start r j → (P (3*a+j) ↔ P (3*a+(j+1)))

theorem Frame.place (s : Bounds a c k n) (h:Frame a c k n r i P)
    (x) (l:3*a+n<x ∨ (x=3*a+r ∧ ¬P (4*a+r))) (u:x≤4*a) (px:P x) :
    ¬Loss a c off (cut a c P x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have idx:=h.idx
  obtain ⟨y,b,g,py,w⟩ : ∃ y,3*a+n<y ∧ y≤4*a ∧ P y ∧ x≠y ∧
      (¬(duo a c P x y) (4*a)) ∧ ¬(duo a c P x y) (3*a+k+n) := by
    by_cases t : x≤3*a+k+n-1
    · by_cases v:P (4*a)
      · refine ⟨4*a,by omega,by omega,v,by omega,fun p=>p.2 (.inl rfl),?_⟩
        rw [Nat.add_assoc];exact fun d=>h.tip.mp v d.1.1
      have u := Classical.byContradiction (mt h.tip.mpr v)
      rw [← Nat.add_assoc] at u
      exact ⟨3*a+k+n,by omega,by omega,u,by omega,fun p=>v p.1.1,fun p=>p.2 (.inl rfl)⟩
    have v :=h.tip
    rw [←Nat.add_assoc] at v
    refine ⟨3*a+(n+2),by omega,by omega,h.mid _ (by omega) (by omega),by omega,?_,?_⟩
    · intro p
      have t':=v.mp p.1.1
      by_cases e:x=4*a
      · exact p.1.2 (.inl (by omega))
      exact t' (by rwa [←show x=3*a+k+n by omega])
    intro p
    by_cases d:x=4*a
    · rw [d] at px;exact v.mp px p.1.1
    exact p.1.2 (.inl (by omega))
  let R:=duo a c P x y
  have eq (z) (a':z≤4*a) : R z ↔ P z ∧ z≠x ∧ z≠y := by
    simp only [R,duo,cut,D,and_assoc]
    exact and_congr_right fun _=>by omega
  intro no
  apply (recursion.mp no).2
  refine ⟨y,⟨py,by unfold D;omega⟩,xMatch (P:=R) s
    (CrestPass.kept s.toSize h.f (by omega) (by omega))
    ((eq _ (by omega)).mpr ⟨h.q0,by omega,by omega⟩) ((eq _ (by omega)).mpr ⟨h.q,by omega,by omega⟩)
    (iff_of_false w.2.1 w.2.2) (fun z p=>by have :=h.top z p.1.1;omega) ?_
    (Narrow.two (by omega) (by omega) (by omega) g px py w.1 h.d c) ?_⟩
  · refine Band.countX (r:=r) (i:=i) s ⟨idx,fun z p=>h.top _ p.1.1,?_⟩
    intro j t v
    have :=v.clean s.e idx
    have same (z) (l:1≤z) (u:z<n) : R (4*a+z) ↔ P (4*a+z) ∧ 4*a+z<x+a := by
      simp only [R,duo,cut,D,and_assoc];exact and_congr_right fun _=>by omega
    rw [same _ (by omega) (by omega),same _ (by omega) (by omega),h.xp _ _ v]
    refine and_congr_right fun p=>?_
    unfold bond start at v
    by_cases e:t=r
    · subst t;rcases l with l|⟨_,g⟩
      · omega
      exact False.elim (g p)
    omega
  apply maxTwo (i:=x-3*a) (j:=y-3*a)
  intro z l u q
  unfold CrestPass.hole at q
  rw [eq _ (by omega),and_iff_right (h.mid _ (by omega) (by omega))] at q
  omega
#print axioms Frame.place
end Ledge
end
end Screen.Coast
