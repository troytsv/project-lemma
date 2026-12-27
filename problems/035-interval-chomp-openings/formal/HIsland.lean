import HBell
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

theorem FullZ.reacts (g : FieldG a c r d m s) (f : FullZ a c d m P)
    (l : 2*a-m+3≤x) (h : x<2*a+m-2) :
    ∃ i, i<m ∧ goodAt a c (clue a m) (cut a c P x) i := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have p := f.long g l h
  have t := crownRight g (f.head g) (x:=x) (by omega) (by omega)
  have k : cut a c P x a := (before (by omega)).mpr f.pivot
  have pick : ∃ i, 3≤i ∧ i≤m-2 ∧ i%2=1 ∧ 2*a-m+i≤x ∧ x<2*a+i := by
    by_cases z : x<2*a+3
    · exact ⟨3,by omega⟩
    exact ⟨m-2,by omega⟩
  obtain ⟨i,u,v,o,l',h'⟩ := pick
  refine ⟨i,by omega,(oddX g t k (by omega) o).mpr ⟨?_,?_⟩⟩
  · rw [Rkeep g (.inr (by omega)),ite_eq_right (by omega),Nat.add_zero]; exact f.parity g
  have eq := popDrop (Q:=cut a c P x) l' h' p (fun y b w=>and_congr_right fun _=>by unfold D; omega)
  have y := f.tip g u v
  unfold spanT at *; omega

theorem gateG (g : FieldG a c r d m s) :
    Local a c (clue a m) (line a d m) (a+m+1) (inner a d) (bell d m) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  constructor
  · intro P f
    change FullZ a c d m P at f
    rw [←show goodAt a c (clue a m) P a ↔ bell d m (slide (a+m+1) (inner a d) P)
      from pivotWin g f]
    refine ⟨?_,fun p=>.inr ⟨a,by omega,p⟩⟩
    rintro (t|⟨x,l,p⟩)
    · exact False.elim ((f.head g).quiet g t)
    rcases f.1.1 _ p.1 with h|h|h
    · exact False.elim (f.noX g h p)
    · exact False.elim (f.noR g h p)
    have z := (f.head g).forbidden g p h (by omega); subst x; exact p
  intro P f i h _
  change FullZ a c d m P at f
  unfold inner hole at h
  obtain ⟨j,u,p⟩ := f.reacts g (x:=a+m+1+i) (by omega) (by omega)
  exact .inr ⟨j,by omega,p⟩

theorem toG (g : FieldG a c r d m s) (x : Nat) :
    Physical.start a c x ↔
      ∃ j, x=8*a-2*c+j ∧ goodAt a c (bell d m) (inner a d) j := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  have a0 : ¬clue a m (line a d m) := by
    have f : Crown a c d m (line a d m) :=
      ⟨whole ..,fun _ l=>.inl l,.inr (.inr (by omega)),fun _ _ _=>.inr (.inr (by omega))⟩
    exact f.quiet g
  have b0 : ¬bell d m (inner a d) := by
    intro t
    exact t.2.1 (m-1) (by omega) (by omega) (.inl (by omega))
  rw [g.toFrame.drop]
  have e (j : Nat) := (gateC g).openings (fun _ h=>.inr (.inr (by omega)))
    (fun _ _=>.inr (by omega)) a0 j
  have v (j : Nat) := (gateG g).openings (fun _ h=>.inr (by omega))
    (fun _ _=>.inr (.inr (by omega))) b0 j
  simp only [e,v]
  constructor
  · rintro ⟨i,u,k,l,j,t,w⟩; exact ⟨j,by omega,w⟩
  rintro ⟨j,h,w⟩
  exact ⟨2*a+s+(a+m+1+j),by omega,a+m+1+j,rfl,j,rfl,w⟩

#print axioms gateG
#print axioms toG

end
end EvenH
