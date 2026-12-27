import HFork
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

theorem smallWings (g : Frame a c r d) (hc : 6≤c) (f : Row a c d P)
    (u : ¬P (a-2)) (v : P (a-1)) (l : b<2) (e : (bot a P+b)%2=0)
    (eq : ∀ z, a≤z → (P z ↔ z=a+b ∨ a+r+2≤z ∧ z<2*a-2)) :
    Loss a c (triple a) P := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  have t (j) : T a P j ↔ j=b ∨ r+2≤j ∧ j<a-2 := by
    unfold T; rw [eq _ (by omega)]; omega
  have w : Wings a c r d P := by
    refine ⟨f,?_,fun h=>u h.2.1,?_,?_⟩
    · intro z p; by_cases k : a≤z
      · have := (eq z k).mp p; omega
      omega
    · intro j k p; have := (t _).mp p; omega
    intro i l p j h y q; have := (t _).mp p; have := (t _).mp q; omega
  have p := (t b).mpr (.inl rfl)
  have z : low a r P=1 := popSingle (by omega) (by omega) p
    (fun j _ k q=>by have := (t _).mp q; omega)
  have h : high a r P=a-2-(r+2) := by
    unfold high
    rw [Gap.intervalPop (fun _=>True) _ (b:=r+2) (d:=a-2) (by omega) (by omega)
      (by intro j l u; rw [t]; rw [true_and]; omega),
      popfull (by intros; trivial)]
  exact (wingsOdd g w (fun q=>q.1 v) (by omega) (by omega)
    ⟨by omega,p,fun j y q=>by have := (t _).mp q; omega⟩
    (j:=a-3) ⟨by omega,by omega,(t _).mpr (by omega),
      fun j y _ q=>by have := (t _).mp q; omega⟩).mpr (by omega)

theorem forkY (g : Frame a c r d) (hc : 6≤c) (s : Fork a c r d P) (w : x=1 ∨ x=a) :
    goodAt a c (triple a) (cut a c P x) (a-2) := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  let b := if x=1 then 0 else 1
  have n : x=1 ∧ b=0 ∨ x=a ∧ b=1 := by unfold b; split <;> omega
  have p : cut a c P x (a-2) := ⟨s.toBand.edge g (by omega) (by omega),by unfold D; omega⟩
  refine ⟨p,smallWings g hc (next (next s.row _) _) (fun q=>q.2 (.inl rfl))
    ⟨⟨s.toBand.edge g (by omega) (by omega),by unfold D; omega⟩,by unfold D; omega⟩
    (b:=b) (by omega) ?_ ?_⟩
  · have := bd (a:=a) (by omega) p c
    have := s.level
    rcases n with ⟨rfl,u⟩|⟨tx,u⟩
    · have := bd (a:=a) (by omega) (s.keep 1 (by omega) (by omega) (.inl (by omega))) c
      omega
    subst x
    have t : bot a (cut a c P a)=bot a P := intact 0 c
    omega
  intro z l
  change duo a c P x (a-2) z ↔ _
  rw [duo_eq,s.only g z l]; unfold Gone D
  clear w
  rcases n with ⟨hx,hb⟩|⟨hx,hb⟩ <;> rw [hx,hb] <;> omega

end
end EvenH
