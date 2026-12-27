import HLocal
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

theorem fromFull (g : FieldG a c r d m s) (f : Front a c (Physical.Board a c)
    (4*a-c+(2*a+s)) P) (u : x<6*a-c) :
    goodAt a c off P x ↔
      (x=5*a-c-2 ∧ pop P (6*a-c+(r-2)) (6*a-c+(a-2))%2=0) ∨
      ∃ i, x=5*a-c+i ∧ d≤m+i ∧ i<r ∧ (i%2=1 ∨ s<i) ∧
        (pop P (6*a-c+min i s) (6*a-c+i) +
        pop P (7*a-c+(i-m)) (7*a-c+min i s))%2=0 ∧
        pop P (7*a-c+max (i-m) (min i s)) (7*a-c+i)%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  let Q := slide (4*a-c) (deck a d) P
  have v := slideFront (deck a d) f (fun j _=>fullAfter g.toFrame.grid.region (by omega) j)
  have k : AllB a c d s Q := by
    exact ⟨⟨v.1,fun j l=>v.2.1 _ (by omega),v.2.2⟩,
      fun j h=>v.2.1 _ (by omega) (.inr (by omega)),
      fun j h=>v.2.1 _ (by omega) (.inr (by omega))⟩
  have cc (l t : Nat) : cs a Q l t=pop P (6*a-c+l) (6*a-c+t) := by
    rw [offsetPop]; apply popEq; intro j _ _
    unfold C Q slide; rw [and_iff_right (show deck a d (2*a+j) from .inr (by omega)),
      show 4*a-c+(2*a+j)=6*a-c+j by omega]
  have dd (l t : Nat) : ds a Q l t=pop P (7*a-c+l) (7*a-c+t) := by
    rw [offsetPop]; apply popEq; intro j _ _
    unfold E3 Q slide; rw [and_iff_right (show deck a d (3*a+j) from .inr (by omega)),
      show 4*a-c+(3*a+j)=7*a-c+j by omega]
  have rule (i) (h : i<a) : goodAt a c (triple a) Q (a+i) ↔
      d≤m+i ∧ i<r ∧ (i%2=1 ∨ s<i) ∧
        (pop P (6*a-c+min i s) (6*a-c+i) +
        pop P (7*a-c+(i-m)) (7*a-c+min i s))%2=0 ∧
        pop P (7*a-c+max (i-m) (min i s)) (7*a-c+i)%2=0 := by
    rw [listB g k h,windowRule,cc,dd,dd]
  rw [moveFirst g.toFrame f (by omega)]
  constructor
  · rintro ⟨j,e,w⟩
    by_cases l : j<a
    · have t := (ruleA g k l).mp w
      rw [cc] at t; exact .inl ⟨by omega,t.2⟩
    obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (Nat.le_of_not_gt l)
    exact .inr ⟨i,by omega,(rule i (by omega)).mp w⟩
  rintro (⟨e,t⟩|⟨i,h,p⟩)
  · exact ⟨a-2,by omega,(ruleA g k (by omega)).mpr ⟨rfl,by rw [cc]; exact t⟩⟩
  exact ⟨a+i,by omega,(rule i (by omega)).mpr p⟩

end
end EvenH
