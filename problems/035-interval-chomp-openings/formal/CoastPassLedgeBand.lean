import CoastPassLedgeStop
import CoastPassLastX
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Ledge
open Narrow Strand


def bond (n r i j t:Nat) : Prop :=
  1≤j ∧ j<n-1 ∧ start r j ∧ (j+1=i ∧ t=j+2 ∨ j+1≠i ∧ t=j+1)

structure Band (a n r i:Nat) (P:Board) : Prop where
  idx : 3≤r ∧ r<n ∧ r%2=1 ∧ (r=i ∨ r=n-1 ∧ i=n-2)
  top : ∀ z,P z → z≤4*a ∨ z<4*a+n ∧ z≠4*a+i
  xp : ∀ j t, bond n r i j t → (P (4*a+j) ↔ P (4*a+t))

theorem bond.clean (e:n%2=0) (idx:3≤r ∧ r<n ∧ r%2=1 ∧ (r=i ∨ r=n-1 ∧ i=n-2))
    (v:bond n r i j t) : 1≤j ∧ j<t ∧ t<n ∧ j≠i ∧ t≠i := by
  unfold bond start at v;omega

theorem Band.mate (h:Band a n r i P) (e:n%2=0) (l:4*a<x) (p:P x) :
    ∃ j t y, bond n r i j t ∧ P y ∧
      (x=4*a+j ∧ y=4*a+t ∨ y=4*a+j ∧ x=4*a+t) := by
  have idx:=h.idx
  have :=h.top x p
  obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤x)
  obtain ⟨j,t,b,w⟩:∃ j t,bond n r i j t ∧ (z=j ∨ z=t) := by
    by_cases b:start r z
    · by_cases v:z+1=i
      · exact ⟨z,z+2,by unfold bond start;unfold start at b;omega,Or.inl rfl⟩
      exact ⟨z,z+1,by unfold bond start;unfold start at b;omega,Or.inl rfl⟩
    unfold start at b
    by_cases q:z-1=i ∧ z=r
    · exact ⟨z-2,z,by unfold bond start;omega,Or.inr rfl⟩
    exact ⟨z-1,z,by unfold bond start;omega,Or.inr rfl⟩
  rcases w with rfl|rfl
  · exact ⟨_,_,_,b,(h.xp _ _ b).mp p,.inl ⟨rfl,rfl⟩⟩
  exact ⟨_,_,_,b,(h.xp _ _ b).mpr p,.inr ⟨rfl,rfl⟩⟩

theorem bond.agree (idx:3≤r ∧ r<n ∧ r%2=1 ∧ (r=i ∨ r=n-1 ∧ i=n-2))
    (v:bond n r i j t) (w:bond n r i x y) :
    (j≠x ∧ j≠y ↔ t≠x ∧ t≠y) := by
  unfold bond start at v w;omega

theorem Band.cutX (h:Band a n r i P) (e:n%2=0) (b:n<a)
    (v:bond n r i j t) (w:x=4*a+j ∧ y=4*a+t ∨ y=4*a+j ∧ x=4*a+t) :
    Band a n r i (duo a c P x y) := by
  have :=v.clean e h.idx
  refine ⟨h.idx,fun z p=>h.top _ p.1.1,?_⟩
  intro z u eq
  have :=eq.clean e h.idx
  have p (v) (l:1≤v) (r:v<n) : duo a c P x y (4*a+v) ↔ P (4*a+v) ∧ v≠j ∧ v≠t := by
    simp only [duo,cut,D,and_assoc];exact and_congr_right fun _=>by omega
  rw [p _ (by omega) (by omega),p _ (by omega) (by omega),h.xp _ _ eq,eq.agree h.idx v]

theorem Band.countX (s:Bounds a c k n) (h:Band a n r i P) :
    pop P (4*a+1) (4*a+n+1)%2=0 := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction g:pop P (4*a+1) (4*a+n+1) using Nat.strongRecOn generalizing P with
  | ind m ih =>
    by_cases z:∀ x,4*a+1≤x → x<4*a+n+1 → ¬P x
    · rw [←g,pop0 z]
    obtain ⟨x,l,u,p⟩:∃ x,4*a+1≤x ∧ x<4*a+n+1 ∧ P x :=
      Classical.byContradiction (fun h=>z (fun x l u p=>h ⟨x,l,u,p⟩))
    obtain ⟨j,t,y,b,q,w⟩:=h.mate s.e l p
    have :=b.clean s.e h.idx
    have eq:=(Narrow.upperPair (a:=a) (by omega) (by omega) (by omega) (by omega) p q (by omega) c).2.2
      (4*a+1) (4*a+n+1) l u (by omega) (by omega) (by omega)
    rw [g] at eq
    have :=ih _ (by omega) (h.cutX (c:=c) s.e (by omega) b w) rfl
    omega
#print axioms Band.countX
end Ledge
end
end Screen.Coast
