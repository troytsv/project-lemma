import ForkDryFanOneBoard
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch Screen.Coast
variable {a c k m g d v t : Nat} {P B:Board}

theorem dryAnswer (s:Bounds a c k m) (f:Room a c (3*a) P)
    (r : 3≤g ∧ g≤m-3 ∧ g%2=1 ∧ m-2≤d ∧ d≤k+g ∨ 4≤g ∧ g≤m-4 ∧ g%2=0 ∧ d=k+(g+1))
    (l:2≤v) (u:v<g) (e:v%2=0) (p:t=0 ∨ v+1<t ∧ t<g)
    (b:∀ z, B z → 2≤z ∧ z<v)
    (a₁:∀ z, 2≤z → z<v → z%2=0 → (B z ↔ B (z+1)))
    (q:∀ z,z≤a→(P (3*a+z) ↔ z≠g ∧ z≠d ∧ z≠k+m ∧ ¬B z ∧ (t=0 ∨ z≠v+1 ∧ z≠t)))
    (cap:∀ z,P z→z<4*a+m) : Answer a c P (3*a+1) (3*a-1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R:=duo a c P (3*a+1) (3*a-1)
  refine ⟨(q 1 (by omega)).mpr ⟨by omega,by omega,by omega,fun h=>by have:=b _ h;omega,by omega⟩,
    ⟨f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,DryOne.board (P:=R) s
    ⟨r,l,u,e,p,b,a₁⟩ ⟨?_,?_⟩ ((f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega)) ?_⟩
  · intro j h;unfold R;rw [duo_eq,and_iff_right (f.haveAt _ (by omega) (by omega))]
    unfold Gone D;omega
  · intro j h;unfold R;rw [duo_eq,q j (by omega)];unfold Gone D DryOne.mark
    by_cases z:B j <;> simp [z] <;> omega
  intro z h;have :=cap _ h.1.1;have h₁:=h.1.2;have h₂:=h.2;unfold D at h₁ h₂;omega

theorem dryOne (s:Bounds a c k m) (f:Room a c (3*a) P)
    (r : 3≤g ∧ g≤m-3 ∧ g%2=1 ∧ m-2≤d ∧ d≤k+g ∨ 4≤g ∧ g≤m-4 ∧ g%2=0 ∧ d=k+(g+1))
    (l:2≤v) (u:v<g) (e:v%2=0) (p:t=0 ∨ v+1<t ∧ t<g)
    (b:∀ z, B z → 2≤z ∧ z<v)
    (a₁:∀ z, 2≤z → z<v → z%2=0 → (B z ↔ B (z+1)))
    (q:∀ z,z≤a→(P (3*a+z) ↔ z≠g ∧ z≠d ∧ z≠k+m ∧ ¬B z ∧ (t=0 ∨ z≠v+1 ∧ z≠t)))
    (cap:∀ z,P z→z<4*a+m) : ¬goodAt a c off P (3*a+1) :=
  (dryAnswer s f r l u e p b a₁ q cap).reject

#print axioms dryAnswer
#print axioms dryOne
end Screen.DuoPass.FanFifth
