import ForkDryFanOneStep
namespace Screen.DuoPass.FanFifth.DryOne
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y b t g d n z : Nat} {P Q F B : Board}
open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass

structure Spec (k m g d v t : Nat) (B:Board) : Prop where
  r : 3≤g ∧ g≤m-3 ∧ g%2=1 ∧ m-2≤d ∧ d≤k+g ∨
      4≤g ∧ g≤m-4 ∧ g%2=0 ∧ d=k+(g+1)
  l : 2≤v
  u : v<g
  e : v%2=0
  p : t=0 ∨ v+1<t ∧ t<g
  b : ∀ z,B z → 2≤z ∧ z<v
  a₁ : ∀ z,2≤z → z<v → z%2=0 → (B z ↔ B (z+1))

def mark (g v t:Nat) (B:Board) (z:Nat) := z=g ∨ B z ∨ t≠0 ∧ (z=v+1 ∨ z=t)

theorem stageOk (g v t z:Nat) : stage g v t z≤3 := by
  unfold stage;repeat' first | split | omega

theorem pendingOk (k d z:Nat) : pending k d z≤1 := by
  unfold pending;split <;> omega

theorem followRule (s:Spec k m g d v t B) (l:3≤z) (o:z%2=1)
    (u:x≤1) (w:y≤1) (c:i≤1) (b:j≤1)
    (m₁:x=1 ↔ mark g v t B z) (m₂:y=1 ↔ mark g v t B (z-1))
    (h₁:i=1 ↔ d=k+z) (h₂:j=1 ↔ d=k+(z-1)) :
    pending k d z=i+j+pending k d (z-2) ∧
    follow (stage g v t z) (stage g v t (z-2)) x y i j (pending k d (z-2))=true := by
  have h : pending k d z=i+j+pending k d (z-2) := by
    unfold pending;split <;> split <;> omega
  have w₁ := pendingOk k d z
  refine ⟨h,?_⟩
  unfold follow;rw [decide_eq_true_eq]
  refine ⟨by omega,?_⟩
  have l₀:=s.l;have v₀:=s.u;have o₀:=s.e;have t₀:=s.p
  have r₀:=s.r
  have empty (z) (b:g<z) : ¬mark g v t B z := by
    have m:¬B z:=fun h=>by have:=s.b _ h;omega
    simp only [mark,m,false_or];omega
  by_cases hi:g+1<z
  · left
    have mx:=mt m₁.mp (empty _ (by omega))
    have my:=mt m₂.mp (empty _ (by omega))
    rw [stage,stage,ite_eq_left (by omega:g≤z),ite_eq_left (by omega:g≤z-2)]
    exact ⟨rfl,by omega,by omega,by omega,rfl⟩
  by_cases fst:z=g+1
  · right;left
    have mx:=mt m₁.mp (empty _ (by omega))
    have my:=m₂.mpr (.inl (by omega))
    rw [stage,stage,ite_eq_left (by omega:g≤z),ite_eq_right (by omega:¬g≤z-2),ite_eq_left (by omega:g=z-2+1)]
    exact ⟨rfl,by omega,my,h₁.mpr (by omega),rfl⟩
  simp only [stage,ite_eq_right (by omega:¬g≤z-2),ite_eq_right (by omega:g≠z-2+1)]
  have equiv : B z ↔ B (z-1) := by
    by_cases q:z-1<v
    · rw [s.a₁ _ (by omega) q (by omega),show z-1+1=z by omega]
    exact iff_of_false (fun v=>by have:=s.b _ v;omega) (fun v=>by have:=s.b _ v;omega)
  by_cases eq:z=g
  · right;right;left
    have mx:=m₁.mpr (.inl eq)
    have my:¬B (z-1):=fun h=>by have:=s.b _ h;omega
    simp only [mark,my,false_or] at m₂
    refine ⟨ite_eq_left (by omega:g≤z),mx,?_⟩
    split
    · exact .inl ⟨by omega,rfl⟩
    exact .inr ⟨by omega,rfl⟩
  right;right;right
  rw [ite_eq_right (by omega:¬g≤z)]
  unfold mark at m₁ m₂
  rw [equiv] at m₁
  by_cases q:z+1=g
  · left
    have w₀ : pending k d z=0:=by unfold pending;rw [ite_eq_right (by omega:¬(k<d ∧ d≤k+z))]
    have my:¬B (z-1):=fun h=>by have:=s.b _ h;omega
    simp only [my,false_or] at m₁ m₂
    refine ⟨ite_eq_left q.symm,by omega,by omega,?_⟩
    split
    · exact .inr ⟨by omega,rfl⟩
    exact .inl ⟨by omega,rfl⟩
  right
  rw [ite_eq_right (Ne.symm q)]
  by_cases f:B (z-1)
  · have :=s.b _ f
    simp only [f,true_or,or_true,iff_true] at m₁ m₂
    rw [ite_eq_right (by omega:¬(v<z ∧ z<t)),ite_eq_right (by omega:¬(v<z-2 ∧ z-2<t))]
    exact .inr ⟨rfl,.inl ⟨by omega,rfl⟩⟩
  simp only [f,false_or] at m₁ m₂
  by_cases a₁:v<z ∧ z<t
  · rw [ite_eq_left a₁];left
    refine ⟨rfl,by omega,?_⟩
    split
    · exact .inl ⟨by omega,rfl⟩
    exact .inr ⟨by omega,rfl⟩
  rw [ite_eq_right a₁];right
  refine ⟨rfl,?_⟩
  split
  · exact .inr ⟨by omega,rfl⟩
  exact .inl ⟨by omega,rfl⟩

end
end Screen.DuoPass.FanFifth.DryOne

