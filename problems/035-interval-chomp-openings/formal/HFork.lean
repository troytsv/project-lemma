import HProngLoss
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

structure Fork (a c r d : Nat) (P : Board) extends Band a c r d 2 P where
  leftB : ∀ j, j<2 → T a P j
  rightB : ∀ j, r+2≤j → j<a → T a P j
  firstC : ¬C a P 0
  secondC : C a P 1

theorem forkAt (g : Frame a c r d) (f : Ready a c d P)
    (b : ∀ j, j<2 → T a P j) (t : ∀ j, r+2≤j → j<a → T a P j)
    (p : ¬C a P 0) (q : C a P 1) : Fork a c r d (cut a c P 2) := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  refine ⟨shortBand g f (by omega) (by omega),?_,?_,fun z=>p z.1,
    ⟨q,by unfold D; omega⟩⟩
  · intro j u; exact ⟨b j u,by unfold D; omega⟩
  intro j l h; exact ⟨t j l h,by unfold D; omega⟩

theorem Fork.bands (g : Frame a c r d) (s : Fork a c r d P) :
    left a P 2=2 ∧ right a r P 2%2=1 ∧ cs a P 0 2=1 := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  unfold left right cs
  rw [popfull (fun j _ u=>s.leftB j u),popfull (fun j l h=>s.rightB j l h),
    popSingle (P:=C a P) (by omega) (by omega) s.secondC (by
      intro j l h t; have n : j≠0 := fun w=>s.firstC (w ▸ t); omega)]
  omega

theorem Fork.only (g : Frame a c r d) (s : Fork a c r d P) (z) (l : a≤z) :
    P z ↔ z=a ∨ z=a+1 ∨ a+r+2≤z ∧ z<2*a ∨ z=2*a+1 := by
  constructor
  · intro p
    have n : z≠2*a+0 := fun t=>s.firstC (show P (2*a+0) from t ▸ p)
    have := s.toBand.slot g l p; omega
  rintro (rfl|rfl|⟨h,u⟩|rfl)
  · exact s.leftB 0 (by decide)
  · exact s.leftB 1 (by decide)
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le l
    exact s.rightB j (by omega) (by omega)
  exact s.secondC

theorem forkB1 (g : Frame a c r d) (hc : 6≤c) (s : Fork a c r d P) :
    goodAt a c (triple a) (cut a c P (a+1)) (c-2) := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  have p : cut a c P (a+1) (c-2) :=
    (before (by omega)).mpr (s.keep _ (by omega) (by omega) (.inl (by omega)))
  have e (z) (l : a≤z) : duo a c P (a+1) (c-2) z ↔ z=a ∨ z=2*a-1 := by
    rw [duo_eq,s.only g z l]; unfold Gone D; omega
  refine ⟨p,prongLoss g ⟨next (next s.row _) _,(e _ (by omega)).mpr (.inl rfl),
    (e _ (by omega)).mpr (.inr rfl),fun z l=>(e z l).mp,?_⟩⟩
  have v := bd (a:=a) (by omega) p c
  rw [intact] at v
  have := s.level; omega

end
end EvenH
