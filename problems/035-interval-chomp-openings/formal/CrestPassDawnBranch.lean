import CrestPassOdd
import CrestPassDawnLeaf
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Screen.Coast.Narrow
set_option maxRecDepth 5000
namespace Dawn


def Start (a m i : Nat) (P : Board) := 2≤i ∧ i≤m ∧ P (3*a+i) ∧
  ∀ j, 2≤j → j<i → ¬P (3*a+j)
def Full (a k m : Nat) (P : Board) := ∀ j, 1≤j → j≤m → P (3*a+(k+j))

theorem branch (s : Bounds a c k m) (h : Rail a c k P) (d : hs a P%2=0)
    (full : Full a k m P) (g : Start a m i P) (e : i%2=0)
    (hi : ∀ y, P y → 4*a+k<y → 4*a+k+3≤y) (v : ys a k P%2=1) :
    ∃ j, P (3*a+j) ∧ Loss a c off (cut a c P (3*a+j)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have nonzero : pop P (4*a+k+1) (5*a) ≠0 := by unfold ys at v;omega
  obtain ⟨y,r,t,q,w⟩:=popMin nonzero
  have :=hi _ q (by omega)
  obtain ⟨b,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a+k≤y)
  obtain ⟨z,n',g',o⟩ : ∃ z, b-1≤z ∧ z≤b ∧ z%2=1 := ⟨b-(b+1)%2,by omega⟩
  have p:=full z (by omega) (by omega)
  let R:=cut a c P (3*a+(k+z))
  have h' : Rail a c k R:=h.trim s (by omega) (by omega) (.inl (by omega))
  have par : hs a R%2=1 := by unfold R;rw [dual s p (by omega) (by omega)];omega
  have cap (x) (t : R x) : x≤4*a+1 := by
    apply Nat.le_of_not_gt;intro u
    have :=h.top _ t.1 (by omega)
    have a₀ : 4*a+k+b≤x := Nat.le_of_not_gt fun y=>w x (by omega) y t.1
    exact t.2 (by unfold D;omega)
  have mid (j) (l : m<j) (u : j≤k) : R (3*a+j) :=
    ⟨h.mid s v _ l u,by unfold D;omega⟩
  refine ⟨_,p,leaf s h' par cap (mid _ (by omega) (by omega)) ?_ ?_⟩
  · rw [pop0 (by intro y l u r;exact r (mid _ (by omega) (by omega)))];omega
  let T:=cut a c R (3*a+1)
  have f:=kept s.toSize h.f (x:=3*a+(k+z)) (y:=3*a+1) (by omega) (by omega)
  have q0 : T (3*a) := ⟨h'.q0,by unfold D;omega⟩
  have low : hs a T%2=0 := by unfold T;rw [dual s h'.q1 (by omega) (by omega)];omega
  have top (t) (r : T t) : t<4*a := by
    have :=cap _ r.1;have :=h'.top _ r.1;have :=r.2;unfold D at this;omega
  have after (j) (l : z<j) (u : j<a) : T (3*a+j) ↔ j≠k+z := by
    have y : P (3*a+j) := by
      by_cases e : j≤k
      · exact h.link s q (by omega) t (by omega) (by omega) (by omega) (by omega)
      rw [show j=k+(j-k) by omega];exact full _ (by omega) (by omega)
    unfold T R cut;rw [and_iff_right y];unfold D;omega
  obtain ⟨l,u,p',g₀⟩:=g
  refine loneOdd s f q0 top low (by omega) (by omega) o after
    (fun j l u=>(after _ (by omega) (by omega)).mpr (by omega))
    ⟨i,l,e,⟨⟨p',by unfold D;omega⟩,by unfold D;omega⟩,?_⟩
  intro j l u r
  by_cases d : j=1
  · subst j;exact r.2 (.inl rfl)
  exact g₀ j (by omega) u r.1.1

#print axioms branch
end Dawn

end
end Screen.DuoPass.FifthHigh
