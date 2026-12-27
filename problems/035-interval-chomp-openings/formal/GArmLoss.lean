import GArm
namespace EvenG
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem armLoss {bL : Bool} (g : F a c r d m s) (f : Arm a c r d m bL P) :
    lost a c d m P ↔ armRule a d m bL P := by
  induction h : count P (2*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    have step (x) (p : P x) : lost a c d m (cut a c P x) ↔ armRule a d m bL (cut a c P x) :=
      ih _ (h ▸ dropSize a c p _ (f.lim _ p)) (f.small x) rfl
    constructor
    · intro w
      have v := recursion.mp w
      by_cases top : ∃ x, a≤x ∧ P x
      · obtain ⟨x,k,p⟩ := top
        by_cases b : bot a P%2=0
        · by_cases z : nUpper a P%2=0
          · exact ⟨v.1,by omega,.inl b⟩
          have e := dropU (c:=c) k (f.lim _ p) p
          exact False.elim (v.2 ⟨_,p,(step _ p).mpr
            ⟨mt (guardUp g k).mp v.1,by omega,.inl (by omega)⟩⟩)
        have z := armOdd g f w (by omega) k p
        by_cases t : nUpper a P%2=1
        · exact ⟨v.1,by omega,.inr z⟩
        obtain ⟨rfl,_,_,p⟩ := z
        have := g.eq; have := g.len; have := g.big
        have := g.room
        have q := bd (a:=a) (by omega) p c
        refine False.elim (v.2 ⟨_,p,(step _ p).mpr ⟨endOff fun j=>j.2 (.inl rfl),?_,.inl (by omega)⟩⟩)
        rw [sameUpper g f (by omega) (by omega)]; omega
      have q : ∀ z, P z → z<a := fun _ p=>Nat.lt_of_not_ge fun h=>top ⟨_,h,p⟩
      have e := ((bareG g q).mp w).2
      have t : nUpper a P=0 := pop0 (fun _ l _ p=>top ⟨_,l,p⟩)
      exact ⟨v.1,by omega,.inl e⟩
    intro e; apply recursion.mpr
    exact ⟨e.1,fun ⟨x,p,h⟩=>armNo g f e p ((step _ p).mp h)⟩

theorem armEven {bL : Bool} (g : F a c r d m s) (f : Arm a c r d m bL P)
    (h : ¬bell d m P) (b : bot a P%2=0) (u : nUpper a P%2=0) : lost a c d m P :=
  (armLoss g f).mpr ⟨h,by omega,.inl b⟩

#print axioms armLoss

end
end EvenG
