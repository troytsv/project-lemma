import MiddlePassTail
namespace MiddlePass.Table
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
  dp : ∀ {P n}, State a c n P → rule n (tail a P) → n≠n49 → n≠n83 →
    ¬goodAt a c off P (3*a+(c-2))
  z : ∀ {P n}, State a c n P → rule n (tail a P) →
    (n=n1 ∨ n=n51 ∨ n=n53 ∨ n=n83) → ¬goodAt a c off P (3*a-3)
  x : ∀ {P}, State a c n28 P → rule n28 (tail a P) → ¬goodAt a c off P (3*a-1)

theorem noZ (s : Rim.Size a c) (v : State a c n P) (u : Smaller a c P)
    (b : Base a c) (e : rule n (tail a P)) (k : ¬crossFail a c n P) :
    ¬goodAt a c off P (3*a-3) := by
  intro w
  have p := v.pin.1.mp w.1
  cases n
  · exact b.z v e (.inl rfl) w
  · contradiction
  · exact two (m:=n16) s v u Z Y rfl rfl rfl rfl e w
  · exact two (m:=n16) s v u Z X rfl rfl rfl rfl e w
  · contradiction
  · contradiction
  · exact k w
  · exact b.z v e (.inr (.inl rfl)) w
  · exact b.z v e (.inr (.inr (.inl rfl))) w
  · exact b.z v e (.inr (.inr (.inr rfl))) w
  exact two (m:=n16) s v u Z Y rfl rfl rfl rfl (Bool.and_eq_true _ _ |>.mp e).1 w

theorem noY (s : Rim.Size a c) (v : State a c n P) (u : Smaller a c P)
    (e : rule n (tail a P)) (k : ¬crossFail a c n P) :
    ¬goodAt a c off P (3*a-2) := by
  intro w
  have p := v.pin.2.1.mp w.1
  cases n <;> try contradiction
  · exact two (m:=n16) s v u Y Z rfl rfl rfl rfl e w
  · exact two (m:=n16) s v u Y X rfl rfl rfl rfl e w
  · exact k (.inl w)
  · exact two (m:=n1) s v u Y R rfl rfl rfl rfl rfl w
  exact k (.inl w)

theorem noX (s : Rim.Size a c) (v : State a c n P) (u : Smaller a c P)
    (b : Base a c) (e : rule n (tail a P)) (k : ¬crossFail a c n P) :
    ¬goodAt a c off P (3*a-1) := by
  intro w
  have p := v.pin.2.2.1.mp w.1
  cases n <;> try contradiction
  · exact two (m:=n16) s v u X Z rfl rfl rfl rfl e w
  · exact two (m:=n16) s v u X Y rfl rfl rfl rfl e w
  · exact b.x v e w
  exact k (.inl w)

theorem noExtra (s : Rim.Size a c) (v : State a c n P) (u : Smaller a c P)
    (b : Base a c) (e : rule n (tail a P)) (k : ¬crossFail a c n P) :
    ¬goodAt a c off P (3*a+(c-2)) ∧ ¬goodAt a c off P (4*a-3) ∧ ¬goodAt a c off P (4*a-2) := by
  refine ⟨?_,?_,?_⟩
  · by_cases t : n=n49
    · subst n;exact two (m:=n1) s v u R J rfl rfl rfl rfl rfl
    by_cases d : n=n83
    · subst n;exact two (m:=n1) s v u R Y rfl rfl rfl rfl rfl
    exact b.dp v e t d
  · intro w
    have p := v.pin.2.2.2.2.2.1.mp w.1
    cases n <;> try contradiction
    · exact two (m:=n1) s v u J R rfl rfl rfl rfl rfl w
    · exact k (.inr w)
    · exact k (.inr w)
    exact k (.inr (.inl w))
  intro w
  have p := v.pin.2.2.2.2.2.2.mp w.1
  cases n <;> try contradiction
  exact k (.inr (.inr w))

end
end MiddlePass.Table
