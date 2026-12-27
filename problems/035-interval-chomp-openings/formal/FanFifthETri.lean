import FanFifthETriZero
import EdgeFifthShift
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open EdgeFifth.Solo
open FifthHigh FifthHigh.ZeroRead

theorem tri (s:Bounds a c k m) (b:i=m-1 ∨ i=m-2) (f:Room a c (4*a-1) P)
    (top:∀ z,4*a-1≤z → (P z ↔ z<5*a-1 ∧ z≠4*a-1 ∧ z≠4*a+2 ∧ z≠4*a+i ∧ z≠4*a+k+3))
    (debt:∀ x, P x → 4*a+(m-3)≤x → x≤4*a+k+1 → Answer a c P (4*a-3) x)
    (back:Answer a c P (4*a-2) (3*a+2)) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=s.e
  have p : Tri a c k m P := by
    refine ⟨⟨f.toReady,fun z l u=>f.haveAt _ l (by omega)⟩,?_,
      (top _ (by omega)).mpr (by omega),fun h=>by have :=(top _ (by omega)).mp h;omega,
      ?_,fun z l u=>(top _ (by omega)).mpr (by omega),?_⟩
    · intro z u
      by_cases l:3*a+z<4*a-1
      · exact iff_of_true (f.haveAt _ (by omega) l) (by omega)
      rw [top _ (by omega)];omega
    · intro z l u _;rw [top _ (by omega),top _ (by omega)];omega
    intro z l;rw [top _ (by omega)];omega
  suffices ∀ x,P x → ¬goodAt a c off P x from
    Interval.recursion.mpr ⟨id,fun ⟨x,q,t⟩=>this _ q ⟨q,t⟩⟩
  intro x q
  by_cases l:x≤3*a
  · exact Narrow.allLow s p.f ((p.q 0 (by omega)).mpr (by omega)) ((p.q 1 (by omega)).mpr (by omega))
      ((p.q (k-1) (by omega)).mpr (by omega)) _ l
  by_cases a0:x=4*a
  · subst x;exact (triZero s b f top).reject
  by_cases u:4*a<x
  · have :=(top _ (by omega)).mp q
    by_cases x1:x=4*a+1
    · subst x;exact ((p.twoX s).flip (by unfold D;omega)).reject
    by_cases lo:x≤4*a+(m-4)
    · exact p.early s (by omega) lo q
    by_cases y:4*a+k+2≤x
    · exact ((p.one s q y).flip (by unfold D;omega)).reject
    exact ((debt x q (by omega) (by omega)).flip (by unfold D;omega)).reject
  by_cases h:x=4*a-2
  · subst x;exact back.reject
  by_cases h:x=4*a-3
  · subst x;exact (debt _ (p.xpos (4*a+(m-3)) (by omega) (by omega)) (by omega) (by omega)).reject
  obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  have :=(p.q z (by omega)).mp q
  by_cases r:z=1
  · subst z;exact (p.one s ((p.cap _ (Nat.le_refl _)).mpr (by omega)) (Nat.le_refl _)).reject
  by_cases v:z=2
  · subst z;exact (p.twoX s).reject
  by_cases g:z≤m-2
  · by_cases y:z%2=1
    · exact (p.arc s (by omega : 3≤z) (by omega) y (j:=m+1) (by omega)).reject
    exact ((p.shore s (i:=2) (j:=z) (by omega)).flip (by unfold D;omega)).reject
  by_cases w:z≤k+3
  · exact ((p.arc s (by omega : 3≤3) (by omega) (by omega) (j:=z) (by omega)).flip (by unfold D;omega)).reject
  by_cases o:(z-k)%2=1
  · exact ((p.arc s (by omega : 3≤z-k) (by omega) o (j:=z) (by omega)).flip (by unfold D;omega)).reject
  exact ((p.arc s (by omega : 3≤z-k+1) (by omega) (by omega) (j:=z) (by omega)).flip (by unfold D;omega)).reject

#print axioms tri
end
end Screen.DuoPass.FanFifth
