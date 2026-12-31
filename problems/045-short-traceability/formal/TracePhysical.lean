import TraceShape

/- Literal checks in the word model. The five-symbol rows below are the
   independent construction and its one-cell change, in their given order. -/
namespace ShortTrace.Letters
set_option autoImplicit false

private def row (a b c d e : Fin 10) : Word 5 10 :=
  fun i => match i.val with
  | 0 => a
  | 1 => b
  | 2 => c
  | 3 => d
  | _ => e

local instance : DecidableEq (Word 5 10) := fun x y =>
  decidable_of_iff (∀ i, x i = y i) ⟨fun h => funext h, fun h i => congrFun h i⟩

def head (a : Fin 10) := row a 0 1 1 1
def x := row 9 0 3 3 3
def p := row 9 1 0 4 4
def r := row 9 2 0 5 5
def party (a : Fin 10) : Code 5 10 := [head a,p,r]
def child := row 9 0 1 4 5
def book (a : Fin 10) : Code 5 10 :=
  [head a, row 9 0 2 2 2, x, p, r, row 9 3 0 6 6,
    row 9 4 4 0 7, row 9 5 5 0 8, row 9 6 6 0 9,
    row 9 7 7 7 0, row 9 8 8 8 0, row 9 9 9 9 0]

theorem baseline : (book 9).Nodup ∧ (book 9).length = 12 ∧
    Repeated (book 9) ∧ ConstantAt (book 9) 0 ∧ Traces (book 9) 3 ∧
    Desc (party 9) child ∧ agree x child = 2 ∧ agree (head 9) child = 3 := by
  have common : ConstantAt (book 9) 0 := by unfold ConstantAt; decide +kernel
  have one : SingleOff (book 9) 0 := by unfold SingleOff Mark; decide +kernel
  refine ⟨by decide +kernel,rfl,?_,common,constant_sufficient (by decide) common one,
          ?_,by decide +kernel,by decide +kernel⟩
  · unfold Repeated Mark
    decide +kernel
  · unfold Desc
    decide +kernel

theorem changed : (book 0).Nodup ∧ Repeated (book 0) ∧ NoConstant (book 0) ∧
    TwoMarks (book 0) ∧ Desc (party 0) child ∧ agree x child = 2 ∧
    (∀ y ∈ party 0, agree y child = 2) ∧ ¬ Traces (book 0) 3 := by
  have desc : Desc (party 0) child := by unfold Desc; decide +kernel
  have inside : ∀ f ∈ party 0, f ∈ book 0 := by decide +kernel
  have ax : agree x child = 2 := by decide +kernel
  have tie : ∀ y ∈ party 0, agree y child = 2 := by decide +kernel
  refine ⟨by decide +kernel,?_,?_,?_,desc,ax,tie,?_⟩
  · unfold Repeated Mark
    decide +kernel
  · unfold NoConstant ConstantAt
    decide +kernel
  · unfold TwoMarks TwoSlots Mark
    decide +kernel
  · intro tr
    obtain ⟨y,hy,win⟩ := tr (party 0) (by decide +kernel) (by decide +kernel)
      (by decide) (fun _ h => inside _ h) child desc x (by decide +kernel) (by decide +kernel)
    rw [ax,tie y hy] at win
    exact Nat.lt_irrefl _ win

/- An injective last column need not give tracing. Here the outsider
   scores strictly more than both parents. -/
def a := row 0 0 0 0 0
def b := row 0 0 1 1 1
def c := row 1 1 0 0 2
def team : Code 5 10 := [b,c]
def mixed : Code 5 10 := [a,b,c]
def w := row 0 0 0 0 1

theorem injective_failure : mixed.Nodup ∧ (∀ y ∈ mixed, ¬ Mark mixed y 4) ∧
    Desc team w ∧ agree a w = 4 ∧ agree b w = 3 ∧ agree c w = 2 ∧
    ¬ Traces mixed 3 := by
  have d : Desc team w := by unfold Desc; decide +kernel
  refine ⟨by decide +kernel,?_,d,by decide +kernel,by decide +kernel,by decide +kernel,?_⟩
  · unfold Mark
    decide +kernel
  · intro tr
    have sub : ∀ u ∈ team, u ∈ mixed := by decide +kernel
    have bad : ∀ y ∈ team, ¬ agree a w < agree y w := by decide +kernel
    obtain ⟨y,hy,win⟩ := tr team (by decide +kernel) (by decide +kernel) (by decide)
      (fun _ h => sub _ h) w d a (by decide +kernel) (by decide +kernel)
    exact bad y hy win

/- Conversely an injective last column can occur in a tracing code that
   fails the proposed shape. Every descendant is the supplying final row. -/
def fan : Code 5 10 := [a,w,row 0 0 0 0 2,row 0 0 0 0 3]

theorem injective_success : fan.Nodup ∧ (∀ y ∈ fan, ¬ Mark fan y 4) ∧
    ¬ (Single fan ∨ ∃ i, ConstantAt fan i ∧ SingleOff fan i) ∧ Traces fan 3 := by
  refine ⟨by decide +kernel,?_,?_,?_⟩
  · unfold Mark
    decide +kernel
  · have h : a ∈ fan := by decide +kernel
    have m0 : Mark fan a 0 := ⟨w,by decide +kernel,by decide +kernel,rfl⟩
    have m1 : Mark fan a 1 := ⟨w,by decide +kernel,by decide +kernel,rfl⟩
    have m2 : Mark fan a 2 := ⟨w,by decide +kernel,by decide +kernel,rfl⟩
    rintro (s | ⟨i,_,off⟩)
    · exact (by decide : (0 : Fin 5) ≠ 1) (s a h 0 1 m0 m1)
    by_cases e : i = 0
    · subst i
      exact (by decide : (1 : Fin 5) ≠ 2) (off a h 1 2 (by decide) (by decide) m1 m2)
    by_cases f : i = 1
    · subst i
      exact (by decide : (0 : Fin 5) ≠ 2) (off a h 0 2 (by decide) (by decide) m0 m2)
    exact (by decide : (0 : Fin 5) ≠ 1) (off a h 0 1 (Ne.symm e) (Ne.symm f) m0 m1)
  · intro Y _ _ _ sub z d u hu out
    obtain ⟨v,hv,last⟩ := d 4
    have common : ∀ f ∈ fan, ∀ g ∈ fan, ∀ i : Fin 5, i ≠ 4 → f i = g i :=
      by decide +kernel
    have ve : v = z := by
      funext i
      by_cases e : i = 4
      · exact e.symm ▸ last
      obtain ⟨g,hg,ez⟩ := d i
      exact (common v (sub hv) g (sub hg) i e).trans ez
    have wins : ∀ f ∈ fan, ∀ g ∈ fan, f ≠ g → agree f g < agree g g :=
      by decide +kernel
    have ne : u ≠ v := fun e => out (e.symm ▸ hv)
    subst z
    exact ⟨v,hv,wins u hu v (sub hv) ne⟩

#print axioms baseline
#print axioms changed
#print axioms injective_failure
#print axioms injective_success
end ShortTrace.Letters
