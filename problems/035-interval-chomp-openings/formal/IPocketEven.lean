import IPocketBottom
namespace Isle
open Interval Layers EvenH
noncomputable section
variable {a c r d x y b i j l k t v z n m s q u w p : Nat} {P Q : Board}

theorem Pocket.safe (g : Shape a c r d m) (f : Pocket a c r d i P)
    (v : x<a) (p : P x) (e : fullBand a r i P) : ¬lose a c (cut a c P x) := by
  have := g.eq; have := g.len; have := g.wideI; have := g.big
  have := g.even; have := g.par; have := g.step
  have := f.early; have := f.two; have z : x≠i := fun t=>f.gap (t ▸ p)
  intro t
  by_cases h : x<i
  · let y := if 0<x then 0 else if i=1 then m else 1
    have b : (y<i ∨ i=1 ∧ y=m) ∧ (x=0 ∨ y=0) ∧ x≠y ∧ y≠i ∧ y<d := by
      unfold y; split <;> try split
      all_goals omega
    have k : cut a c P x y := (hkeep v (by omega)).mpr
      ⟨f.small g (by omega) (by omega),by omega⟩
    exact deny t (x:=y) ⟨k,f.leftClear g h p b.1 k b.2.1 e.2.1⟩
  let y := if x=2*m then m else 2*m
  have b : (y=m ∨ y=2*m) ∧ (x=2*m ∨ y=2*m) ∧ x≠y := by unfold y; split <;> omega
  have k : cut a c P x y :=
    (hkeep v (by omega)).mpr ⟨f.small g (by omega) (by omega),by omega⟩
  exact deny t (x:=y) ⟨k,f.rightClear g (by omega) v p b.1 k b.2.1 e.1⟩

theorem Pocket.evenLoss (g : Shape a c r d m) (f : Pocket a c r d i P)
    (e : fullBand a r i P) : lose a c P := by
  refine EvenG.closeFamily (I:=fun Q=>Pocket a c r d i Q ∧ fullBand a r i Q)
    ⟨f,e⟩ ⟨_,f.cap⟩ (fun _ _ v=>v) ?_
  rintro Q ⟨b,t⟩ x ⟨p,v⟩
  by_cases l : x<a
  · exact False.elim (b.safe g l p t v)
  have h := Nat.le_of_not_lt l
  obtain ⟨y,u,w,r⟩ := repair g (b.above h) (disturb g b t h p)
  exact ⟨_,w,(b.above h).above u,r⟩

theorem Pocket.fail (g : Shape a c r d m) (f : Pocket a c r d i P)
    (u : recoverable a r i P) : ¬lose a c P := by
  obtain ⟨x,l,p,e⟩ := repair g f u
  exact fun v=>deny v (x:=x) ⟨p,(f.above l).evenLoss g e⟩

#print axioms Pocket.evenLoss
end
end Isle
