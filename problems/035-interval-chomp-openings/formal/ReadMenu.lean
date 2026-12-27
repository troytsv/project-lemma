import AtlasPicks
import AtlasFull

namespace CheckMenu
open JournalSix Interval

theorem raw : ∀ a C b : Nat, 10≤C → C%2=0 → 4*C≤a+3 →
    ((∃ l:List Nat, l.length≤b ∧ ∀ c, 0<c → c≤C → Wins a c .A (S a c) →
       ∃ x, x∈l ∧ opening a c x) ↔
      if a%2=0 then C≤2*b+4 else 2≤b ∧ C≤8*2^(b-2)) :=
  fun _ _ b p h w => Picks.original Atlas.complete p h w b

theorem four : ∀ c : Nat, 0<c → c≤20 → Wins 77 c .A (S 77 c) →
    ∃ x, x∈[77,839,1133,1117] ∧ opening 77 c x := by
  intro c p t f
  have lt : c<77 := by omega
  have g:=Atlas.complete 77 c p lt (by omega)
  have w := (resultOfList p lt g).mp f
  suffices forecast 77 c 77 ∨ forecast 77 c 839 ∨ forecast 77 c 1133 ∨ forecast 77 c 1117 by
    rcases this with h|h|h|h
    · exact ⟨77,by decide,(g _).mpr h⟩
    · exact ⟨839,by decide,(g _).mpr h⟩
    · exact ⟨1133,by decide,(g _).mpr h⟩
    exact ⟨1117,by decide,(g _).mpr h⟩
  unfold winner at w
  by_cases d : c%2=1
  · exact .inl (.inl (by omega))
  right
  by_cases v : c=6
  · exact .inl (.inr (.inl (by omega)))
  right
  by_cases u : c≤16
  · exact .inl (.inr (.inr (.inr (by omega))))
  exact .inr (.inr (.inr (.inr (by omega))))

theorem examples :
    (∀ l:List Nat, l.length≤3 → ¬ ∀ c, 0<c → c≤20 → Wins 77 c .A (S 77 c) →
       ∃ x, x∈l ∧ opening 77 c x) ∧
    (∀ l:List Nat, l.length≤7 → ¬ ∀ c, 0<c → c≤20 → Wins 78 c .A (S 78 c) →
       ∃ x, x∈l ∧ opening 78 c x) := by
  constructor
  · intro l h u
    have f:=(raw 77 20 3 (by decide) rfl (by decide)).mp ⟨l,h,u⟩
    exact (by decide : ¬(if 77%2=0 then 20≤2*3+4 else 2≤3 ∧ 20≤8*2^(3-2))) f
  intro l h u
  have f:=(raw 78 20 7 (by decide) rfl (by decide)).mp ⟨l,h,u⟩
  exact (by decide : ¬(if 78%2=0 then 20≤2*7+4 else 2≤7 ∧ 20≤8*2^(7-2))) f

#print axioms raw
#print axioms four
#print axioms examples
end CheckMenu

