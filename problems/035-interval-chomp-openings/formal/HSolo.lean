import HChoice
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}
variable {m s q : Nat}

theorem oneRow {A I : Mark} {u : Nat} (h : I P) (f : bounded P) (size : u≤l+a)
    (quiet : ∀ Q, I Q → ¬A Q)
    (only : ∀ Q, I Q → ∀ x, goodAt a c A Q x → l≤x ∧ x<u)
    (step : ∀ Q, I Q → ∀ x, l≤x → x<u → Q x → I (cut a c Q x)) :
    Loss a c A P ↔ pop P l u%2=0 := by
  have w : Clearing a c A I (span l u) (fun _=>False) u := by
    refine ⟨?_,?_,?_,quiet,fun Q e x p=>.inl (only Q e x p),?_,?_⟩
    · intro x v; exact v.elim (fun t=>t.2) False.elim
    · rintro x y (⟨⟨b,h⟩,⟨s,k⟩⟩|⟨z,_⟩) v
      · unfold D at v; omega
      exact False.elim z
    · intro x y p; exact False.elim p
    · intro Q e x v; have t := v.resolve_right (fun p=>p)
      exact step Q e x t.1 t.2
    intro Q e x q; exact False.elim q
  rw [w.loss h f,tallySpan _ (Nat.le_refl _),
    show tally u (fun _=>False) P=0 from pop0 (fun _ _ _ q=>q.1),and_iff_left (by decide)]

structure Stump (a c d m : Nat) (P : Board) extends Crown a c d m P where
  gone : ¬P a
  odd : Rn d m P%2=1
  cap : ∀ x, P x → x<a+d+1

theorem Stump.stay (g : FieldG a c r d m s) (f : Stump a c d m P)
    (l : a+m<x) : Stump a c d m (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  exact ⟨crownRight g f.toCrown (by omega) l,fun t=>f.gone t.1,
    by rw [Rkeep g (.inr (by omega))]; exact f.odd,fun y p=>f.cap _ p.1⟩

theorem Stump.only (g : FieldG a c r d m s) (f : Stump a c d m P)
    (w : goodAt a c (clue a m) P x) : a+m+1≤x ∧ x<a+d+1 := by
  have := g.eq; have := g.len; have := g.width; have := g.big
  have := g.even; have := g.dEven; have := g.par; have := g.step
  have := g.room; have := g.zone
  refine ⟨?_,f.cap _ w.1⟩
  rcases f.row.1 x w.1 with h|h|h
  · have v := ((xMoves g f.toCrown h).mp w).1
    exact False.elim (v.elim (fun q=>f.gone q.1) (fun q=>by have := f.odd; omega))
  · have p : ring d m x := h
    have v := (crownMove g f.toCrown (by have := p.1; omega : m<x)).mpr
      (by unfold ring at p; omega)
    apply False.elim; apply (recursion.mp w.2).2
    refine ⟨2,(xMoves g v (by omega : 2<m)).mpr ⟨.inr
      ⟨fun q=>f.gone q.1,by omega,by decide,by have := Rdrop g w.1 p; have := f.odd; omega⟩,?_⟩⟩
    unfold spanT
    rw [pop0 (by intro z l _ q; have := f.cap z q.1; omega)]
  apply Nat.le_of_not_gt; intro p
  exact f.gone ((f.toCrown.forbidden g w h (by omega)) ▸ w.1)

theorem stumpLoss (g : FieldG a c r d m s) (f : Stump a c d m P) :
    Loss a c (clue a m) P ↔ pop P (a+m+1) (a+d+1)%2=0 := by
  have := g.eq; have := g.len; have := g.step
  exact oneRow (I:=Stump a c d m) f ⟨_,f.cap⟩ (by omega)
    (fun _ y=>y.toCrown.quiet g) (fun _ y _ p=> y.only g p)
    (fun _ y _ l _ _=> y.stay g (by omega))

end
end EvenH
