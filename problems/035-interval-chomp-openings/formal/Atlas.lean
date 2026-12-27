import Play
namespace Interval.Atlas
open JournalSix
variable {a c x : Nat}

/-- An arithmetic progression (possibly empty), in increasing order. -/
def row (a c : Nat) : Nat × Nat × Nat :=
  if c%2=1 ∧ a%2=1 then (a,2,(a-c)/2+1)
  else if c=6 then (if a%2=1 then 11*a-8 else 16*a-26,1,1)
  else if 8≤c ∧ c%2=0 ∧ a%2=0 then (15*a-4*c-1,a-1,2)
  else if 10≤c ∧ c%2=0 ∧ a%2=1 then (15*a-2*c-2,2,c/2-1)
  else (0,1,0)

def menu (a c : Nat) :=
  let (start,step,len) := row a c
  List.range' start len step

theorem ends (_p : 0<c) (h : c<a) :
    (menu a c).length=(row a c).2.2 ∧ (menu a c).Nodup := by
  have f : 0<(row a c).2.1 := by
    unfold row
    repeat' first | split | (simp; done) | (simp; omega) | omega
  unfold menu
  generalize row a c = u at *
  rcases u with ⟨s,d,n⟩
  exact ⟨List.length_range',List.nodup_range' d f⟩

theorem isRow (p : 0<c) (h : c<a) : x ∈ menu a c ↔ forecast a c x := by
  unfold menu row
  by_cases t : c%2=1 ∧ a%2=1
  · simp only [ite_eq_left t,List.mem_range']
    unfold forecast
    constructor
    · rintro ⟨i,k,z⟩;omega
    intro l
    exact ⟨(x-a)/2,by omega,by omega⟩
  rw [ite_eq_right t]
  by_cases e : c=6
  · rw [ite_eq_left e]
    by_cases u : a%2=1 <;> simp [u,forecast] <;> omega
  rw [ite_eq_right e]
  by_cases ev : 8≤c ∧ c%2=0 ∧ a%2=0
  · simp [ev.1,ev.2.1,ev.2.2,forecast,List.range'] <;> omega
  rw [ite_eq_right ev]
  by_cases g : 10≤c ∧ c%2=0 ∧ a%2=1
  · simp only [ite_eq_left g,List.mem_range']
    unfold forecast
    constructor
    · rintro ⟨i,k,z⟩;omega
    intro l
    exact ⟨(x+2*c+2-15*a)/2,by omega,by omega⟩
  simp [g,forecast] <;> omega

theorem won (r : Region a c) (law : ∀ y, opening a c y ↔ forecast a c y) :
    (Wins a c .A (S a c) ↔ winner a c) ∧
    (Wins a c .B (S a c) ↔ ¬winner a c) := by
  have l := r.2.1
  have f := resultOfList r.1 l law
  refine ⟨f,fun b t => exclusive b (f.mpr t),?_⟩
  intro t
  rw [represent r .empty, show Physical.positive (S a c)=Physical.Board a c by
    funext y; exact propext (and_congr_right fun _ => Physical.monoid l)]
  exact recursion.mpr ⟨id,fun ⟨y,g⟩ =>
    t ((nonempty r.1 l).mp ⟨y,(law y).mp ((physicalOpen r).mpr g)⟩)⟩

#print axioms ends
#print axioms isRow
#print axioms won
end Interval.Atlas
