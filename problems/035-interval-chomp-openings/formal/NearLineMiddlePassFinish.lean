import NearLineMiddlePassTail
namespace NearPass.Table
open Interval Band
noncomputable section
variable {a c x y i j t : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Name Token
variable {n m : Name}


structure Base (a c : Nat) : Prop where
  cap : ∀ {P n}, State a c n P → (goodAt a c off P (3*a-4) ↔ side n (tail a P))
  begin : ∀ {P n}, State a c n P → rule n (tail a P) →
    ∀ i, i<3*a-4 → ¬goodAt a c off P i
  next : ∀ {P n}, State a c n P → rule n (tail a P) →
    ∀ i, 3*a≤i → i<4*a-3 → i≠3*a+(c-2) → ¬goodAt a c off P i
  dp : ∀ {P n}, State a c n P → rule n (tail a P) → n≠n49 →
    ¬goodAt a c off P (3*a+(c-2))
  z : ∀ {P n}, State a c n P → ¬goodAt a c off P (3*a-3)

theorem noY (v : State a c n P) : ¬goodAt a c off P (3*a-2) := by
  intro w
  have p := v.pin.2.1.mp w.1
  cases n <;> contradiction

theorem noX (s : NearRim.Size a c) (v : State a c n P) (u : Smaller a c P)
    (k : ¬crossFail a c n P) :
    ¬goodAt a c off P (3*a-1) := by
  intro w
  have p := v.pin.2.2.1.mp w.1
  cases n <;> try contradiction
  · exact two (m:=n1) s v u X R rfl rfl rfl rfl rfl w
  exact k (.inl w)

theorem noExtra (s : NearRim.Size a c) (v : State a c n P) (u : Smaller a c P)
    (b : Base a c) (e : rule n (tail a P)) (k : ¬crossFail a c n P) :
    ¬goodAt a c off P (3*a+(c-2)) ∧ ¬goodAt a c off P (4*a-3) ∧ ¬goodAt a c off P (4*a-2) := by
  refine ⟨?_,?_,?_⟩
  · by_cases t : n=n49
    · subst n;exact two (m:=n1) s v u R J rfl rfl rfl rfl rfl
    exact b.dp v e t
  · intro w
    have p := v.pin.2.2.2.2.2.1.mp w.1
    cases n <;> try contradiction
    · exact two (m:=n1) s v u J R rfl rfl rfl rfl rfl w
    exact k (.inr w)
  intro w
  have p := v.pin.2.2.2.2.2.2.mp w.1
  cases n <;> contradiction

end
end NearPass.Table
