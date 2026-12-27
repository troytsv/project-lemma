import FanFifthStrait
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

theorem Bank.mass (s : Bounds a c k m) (p : Bank a c k m i j P) (l:3≤j) :
    EdgeFifth.Solo.mass a k P (m-2)%2=0 := by
  have :=s.l;have :=s.w;have :=s.sum;have :=s.offset;have :=p.l;have :=p.u;have :=p.keys
  unfold EdgeFifth.Solo.mass
  rw [popfull (l:=3*a+k+3)]
  · have d : pop P (3*a+3) (3*a+(m-2)+1)+2=3*a+(m-2)+1-(3*a+3) := by
      refine pairPop (i:=3*a+i) (j:=3*a+j) (by omega) (by omega) (by omega) (by omega) (by omega) ?_
      intro z b t;obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤z)
      rw [p.q _ (by omega)];omega
    omega
  intro z l h;obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤z)
  exact (p.q _ (by omega)).mpr (by omega)

theorem Bank.lane (s : Bounds a c k m) (p : Bank a c k m i j P) (l:3≤j) (t:P (4*a)) (b:i<u) (h:u≤m-2)
    (y:P (4*a+k+u)) (v:∀ z, i<z → z<u → ¬P (4*a+k+z))
    (xok:(3≤x ∧ x<u ∧ x≠i ∧ x≠j ∧ u=m-2) ∨ (x=k+u+1 ∧ u<m-2))
    (twin:∀ z, 3≤z → z+1<u → z%2=1 →
      ((z≠i ∧ z≠j ∧ z≠x) ↔ (z+1≠i ∧ z+1≠j ∧ z+1≠x))) :
    Answer a c P (3*a+(k+m-1)) (3*a+x) := by
  have :=s.l;have :=s.w;have :=s.sum;have :=s.offset;have :=p.l;have :=p.u;have :=p.keys
  let R:=Interval.duo a c P (3*a+(k+m-1)) (3*a+x)
  have f:=kept (x:=3*a+(k+m-1)) (y:=3*a+x) s.toSize p.f (by omega) (by omega)
  have q (z) (v:z<a) : R (3*a+z) ↔ z≠1 ∧ z≠i ∧ z≠j ∧ z≠x ∧ z<k+m-1 := by
    unfold R Interval.duo cut D;rw [p.q z v];omega
  have yr:R (4*a+k+u):=⟨⟨y,by unfold D;omega⟩,by unfold D;omega⟩
  have px:P (3*a+x):=(p.q x (by omega)).mpr (by omega)
  refine ⟨(p.q _ (by omega)).mpr ⟨by omega,by omega,by omega,.inr ⟨rfl,t⟩⟩,
    ⟨px,by unfold D;omega⟩,Lane.loss (P:=R) (u:=u) s ⟨⟨f,by omega,by omega,
      (q 0 (by omega)).mpr (by omega),fun w=>by have :=(q 1 (by omega)).mp w;omega,
      (q 2 (by omega)).mpr (by omega),⟨⟨t,by unfold D;omega⟩,by unfold D;omega⟩,
      fun _ l r=>GapPass.covered s f yr l r,?_,?_,yr⟩,?_,?_⟩⟩
  · intro z l u;rw [q _ (by omega)];omega
  · intro z w;rcases p.t z w.1.1 with h|h
    · exact .inl h
    right;have a₀:=w.1.2;have a₁:=w.2;unfold D at a₀ a₁
    apply Nat.le_antisymm (by omega)
    apply Nat.le_of_not_gt;intro d
    obtain ⟨z,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a+k≤z)
    exact v _ (by omega) (by omega) w.1.1
  · have d:=massLoss (Q:=R) s px (by omega) (by
      intro z d;exact ⟨fun v=>⟨v.1.1,by have :=v.2;unfold D at this;omega⟩,
        fun v=>⟨⟨v.1,by unfold D;omega⟩,by have :=v.2;unfold D;omega⟩⟩)
    have :=p.mass s l;omega
  intro z l h e;rw [q _ (by omega),q _ (by omega)]
  have :=twin z l h e;omega

end
end Screen.DuoPass.FanFifth
