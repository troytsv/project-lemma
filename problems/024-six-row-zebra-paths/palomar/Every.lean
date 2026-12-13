module

public import Limit5
public import Limit9
public import Limit11
public import Limit12
public import Tiny
public import ShortRuns

@[expose] public section


namespace ShortSix
open Zebra
def longest : ℕ → ℕ
  | 0 => 0
  | 1 => 1
  | 2 => 1
  | 3 => 2
  | 4 => 5
  | 5 => 26
  | 6 => 31
  | 7 => 36
  | 8 => 41
  | 9 => 48
  | 10 => 56
  | 11 => 62
  | 12 => 68
  | 13 => 74
  | n => SixRow.bound n

private theorem lengthsOf {n k : ℕ}
    (bot : HasZebraPath 6 n k) (top : ∀ {t}, HasZebraPath 6 n t → t ≤ k) (m : ℕ) :
    HasZebraPath 6 n m ↔ m ≤ k := by
  refine ⟨top, fun h => ?_⟩
  obtain ⟨f,hf⟩ := bot
  exact ⟨_,path_shorten h hf⟩

theorem complete (n m : ℕ) : SixRow.existsRun 6 n m ↔ m ≤ longest n := by
  by_cases big : 14 ≤ n
  · have eq : longest n = SixRow.bound n := by unfold longest; split <;> omega
    rw [eq]
    exact (SixRow.lengths n m big).1
  change Physical.existsPath 6 n m ↔ _
  rw [Physical.sameDomain]
  interval_cases n
  · constructor
    · rintro ⟨f,_⟩
      change m ≤ 0
      by_contra! h
      exact Fin.elim0 (f ⟨0,h⟩).2
    · intro h
      have e : m = 0 := Nat.eq_zero_of_le_zero h
      subst m
      exact ⟨fun i => Fin.elim0 i,fun i => Fin.elim0 i,fun i => Fin.elim0 i⟩
  · exact lengthsOf lower1 upper1 m
  · exact lengthsOf lower2 upper2 m
  · exact lengthsOf lower3 upper3 m
  · exact lengthsOf lower4 upper4 m
  · exact lengthsOf lower5 Case5.upper m
  · exact lengthsOf lower6 upper6 m
  · exact lengthsOf lower7 upper7 m
  · exact lengthsOf lower8 upper8 m
  · exact lengthsOf lower9 Case9.upper m
  · exact lengthsOf lower10 upper10 m
  · exact lengthsOf lower11 Case11.upper m
  · exact lengthsOf lower12 Case12.upper m
  · exact (Physical.sameDomain 6 13 m).symm.trans (SixRow.last m).1

theorem either (n m : ℕ) :
    (SixRow.existsRun 6 n m ↔ m ≤ longest n) ∧
    (SixRow.existsRun n 6 m ↔ m ≤ longest n) :=
  ⟨complete n m,(Physical.transpose n 6 m).trans (complete n m)⟩

theorem optimal (n : ℕ) : IsGreatest {m | SixRow.existsRun 6 n m} (longest n) :=
  ⟨(complete n _).2 le_rfl,fun m h => (complete n m).1 h⟩

#print axioms complete
#print axioms either
#print axioms optimal
end ShortSix
