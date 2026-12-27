import AtlasBounds
import AtlasFull
namespace CheckCaps
open JournalSix Interval.Atlas

theorem raw : (∀ a b:Nat,
   ((∀ c:Nat, 0<c → c<a → 4*c≤a+3 → Wins a c .A (S a c) →
        ∃ x, x≤b ∧ opening a c x) ↔
     (if a%2=0 then if 22≤a then 16*a-26 else 0
      else if 37≤a then 15*a-22 else if 21≤a then 11*a-8 else if 3≤a then a else 0) ≤ b) ∧
   ((∀ c:Nat, 0<c → c<a → 4*c≤a+3 → ∀ x, opening a c x → x≤b) ↔
     (if a%2=0 then if 22≤a then 16*a-26 else 0
      else if 37≤a then 15*a-16 else if 21≤a then 11*a-8 else if 3≤a then 2*a-1 else 0) ≤ b)) ∧
   ∀ a c x : Nat, 0<c → c<a → 4*c≤a+3 → opening a c x →
     x+26≤16*a ∧ (x+26=16*a ↔ c=6 ∧ a%2=0) :=
  ⟨caps complete,fun _ _ _ h l r u => uniform complete h l r u⟩

#print axioms raw
end CheckCaps
