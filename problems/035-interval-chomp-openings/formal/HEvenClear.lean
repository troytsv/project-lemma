import HEvenPath
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

def tMass (d m : Nat) (P : Board) := Xn P m + Rn d m P

theorem evenClear (g : FieldG a c r d m s) :
    Counters a c (clue a m) (fun Q=>∃ i, EvenPath a c d m i Q) (tMass d m) (tips a m) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨?_,?_,?_⟩
  · rintro Q ⟨_,t⟩; exact t.quiet
  · rintro Q ⟨i,f⟩ x v
    have n := (recursion.mp v.2).1
    rcases f.toDome.places v.1 with h|h|h|⟨l,h⟩|h
    · have c0 := cutX g h (Nat.le_refl _) v.1
      refine ⟨⟨_,f.more g h (Classical.byContradiction (fun p=>n (f.xTrap g h p)))⟩,.inl ?_⟩
      unfold tMass; rw [Rkeep g (.inl h)]; omega
    · refine ⟨⟨_,f.again g (.inl h)⟩,.inl ?_⟩
      have := Rdrop g v.1 h
      unfold tMass; rw [keepX (by have := h.1; omega)]; omega
    · subst x; exact False.elim (n (f.pinTrap g))
    · exact False.elim (n (f.wTrap g l h v.1))
    refine ⟨⟨_,f.again g (.inr h)⟩,.inr ?_⟩
    have := tipDrop g v.1 (by have := h.1; omega) (f.toDome.size g _ v.1); omega
  rintro Q ⟨i,f⟩ w
  by_cases o : tMass d m Q%2=1
  · by_cases q : Rn d m Q≠0 ∨ tips a m Q≠0
    · obtain ⟨x,u,p⟩ := ringTake g f.toDome q
      refine ⟨x,p,⟨i,f.again g (.inl u)⟩,?_,by rw [f.toDome.noTip g u]⟩
      have := Rdrop g p u
      unfold tMass at *; rw [keepX (by have := u.1; omega)]; omega
    obtain ⟨x,p,h,k⟩ := f.choice g (by unfold tMass at o; omega)
    have := cutX g h (Nat.le_refl _) p
    refine ⟨x,p,⟨_,f.more g h k⟩,?_,by rw [tipLess (by omega)]⟩
    unfold tMass at *; rw [Rkeep g (.inl h)]; omega
  obtain ⟨x,l,u,p⟩ := popPoint (show tips a m Q≠0 by omega)
  have v := f.valid
  have e := (f.roof _ p).resolve_left (by omega)
  refine ⟨x,p,⟨_,f.again g (.inr e)⟩,?_,by have := tipDrop g p l u; omega⟩
  unfold tMass at *; rw [keepX (by omega),Rkeep g (.inr (by omega))]; omega

theorem evenX (g : FieldG a c r d m s) (f : Crown a c d m P)
    (v : ¬P a) (h : i<m) (l : 2≤i) (o : i%2=0) :
    goodAt a c (clue a m) P i ↔ Rn d m P%2=0 ∧ spanT a m i P%2=0 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have q : EvenPath a c d m i (cut a c P i) :=
    ⟨dome g f h (z:=1) (by omega) (iff_of_false v (by decide)),l,o,
      ⟨f.pin,by unfold D; omega⟩⟩
  have w := cutX g h (Nat.le_refl _) (f.full _ h)
  rw [crownX f (by omega)] at w
  rw [goodAt,and_iff_right (f.full _ h),(evenClear g).loss (P:=cut a c P i)
    ⟨_,q⟩ (cutBound ..),tMass,Rkeep g (.inl h),tipCount g h]
  omega

#print axioms evenClear
#print axioms evenX

end
end EvenH
