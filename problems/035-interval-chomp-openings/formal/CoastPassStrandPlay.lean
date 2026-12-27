import CoastPassStrand
import DuoPassYPairsCount
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Strand
open Narrow

theorem twinned_even (s : Bounds a c k n) (p : twinned n (4*a) P) :
    pop P (4*a+1) (4*a+n+1)%2=0 := by
  have :=s.e
  rw [show 4*a+n+1=4*a+1+2*(n/2) by omega]
  apply DuoPass.Y.pairedCount
  intro j l
  rw [show 4*a+1+2*j+1=4*a+((1+2*j)+1) by omega, Nat.add_assoc]
  exact p (1+2*j) (by omega) (by omega) (by omega)

structure Rack (a c k n : Nat) (P : Board)  : Prop extends Core a c k n P where
  q : P (3*a+1)
  d : Narrow.even a P
  cap : ∀ z,P z → z≤4*a+n
  xp : twinned n (4*a) P

theorem Rack.place (s : Bounds a c k n) (h : Rack a c k n P)
    (x) (l:3*a+n<x) (u:x≤4*a) (px:P x) : ¬Loss a c off (cut a c P x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  obtain ⟨y,b,g,py,w⟩ : ∃ y,3*a+n<y ∧ y≤4*a ∧ P y ∧ x≠y ∧ (y=3*a+(n+2) ∨ 3*a+k<y) ∧
      (¬(duo a c P x y) (4*a)) ∧ ¬(duo a c P x y) (3*a+k+n) := by
    by_cases t : x≤3*a+k+n-1
    · by_cases v:P (4*a)
      · refine ⟨4*a,by omega,by omega,v,by omega,.inr (by omega),fun p=>p.2 (.inl rfl),?_⟩
        rw [Nat.add_assoc];exact fun d=>h.tip.mp v d.1.1
      have u := Classical.byContradiction (mt h.tip.mpr v)
      rw [← Nat.add_assoc] at u
      exact ⟨3*a+k+n,by omega,by omega,u,by omega,.inr (by omega),fun p=>v p.1.1,fun p=>p.2 (.inl rfl)⟩
    have v :=h.tip
    rw [←Nat.add_assoc] at v
    refine ⟨3*a+(n+2),by omega,by omega,(h.mid _ (by omega) (by omega)).mpr (by omega),by omega,.inl rfl,?_,?_⟩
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
  have eq (z) (a':z≤4*a+n) : R z ↔ P z ∧ z≠x ∧ z≠y := by
    simp only [R,duo,cut,D,and_assoc]
    exact and_congr_right fun _=>by omega
  intro no
  apply (recursion.mp no).2
  refine ⟨y,⟨py,by unfold D;omega⟩,xMatch (P:=R) s
    (CrestPass.kept s.toSize h.f (by omega) (by omega))
    ((eq _ (by omega)).mpr ⟨h.q0,by omega,by omega⟩) ((eq _ (by omega)).mpr ⟨h.q,by omega,by omega⟩)
    (iff_of_false w.2.2.1 w.2.2.2) (fun z p=>by have :=h.cap z p.1.1;omega) ?_
    (Narrow.two (by omega) (by omega) (by omega) g px py w.1 h.d c) ?_⟩
  · rw [popEq (Q:=P)]
    · exact twinned_even s h.xp
    intro z l u;rw [eq _ (by omega)];exact and_iff_left (by omega)
  have wy:=w.2.1
  apply maxTwo (i:=n+1) (j:=if 3*a+k<y then x-3*a else n+2)
  intro z l u q
  unfold CrestPass.hole at q
  rw [eq _ (by omega),h.mid _ (by omega) (by omega)] at q
  split
  · omega
  have :3*a+k<x:=by
    apply Classical.byContradiction;intro d
    have h₁:=w.2.2.1
    have h₂:=w.2.2.2
    by_cases e:P (4*a)
    · exact h₁ ((eq _ (by omega)).mpr ⟨e,by omega,by omega⟩)
    have z:=Classical.byContradiction (mt h.tip.mpr e)
    rw [←Nat.add_assoc] at z
    exact h₂ ((eq _ (by omega)).mpr ⟨z,by omega,by omega⟩)
  omega
#print axioms Rack.place
end Strand
end
end Screen.Coast
