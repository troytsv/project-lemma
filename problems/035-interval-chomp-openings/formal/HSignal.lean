import HWings
import SplitValue
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

structure Arc (a c d : Nat) (P : Board) : Prop where
  row : Row a c d P
  missing : ¬(P (a-3) ∧ P (a-2) ∧ P (a-1))
  weight : bot a P%2=0
  guard : ¬triple a P
  full : ∀ i, i<d → P i
  top : ∀ x, P x → 2*a≤x → 2*a+d≤x

def signal (a r : Nat) (P : Board) (i : Nat) :=
  pair a r P i ∧ ∃ b j, first a r P b ∧ topEnd a r P j ∧ (b+j+r)%2=1

theorem Arc.after (g : Frame a c r d) (s : Arc a c d P) (h : i<d) :
    Wings a c r d (cut a c P i) := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven
  refine ⟨next s.row _,?_,fun q => s.missing ⟨q.1.1,q.2.1.1,q.2.2.1⟩,?_,?_⟩
  · intro x p
    apply Nat.lt_of_not_ge; intro l
    have := s.top x p.1 l
    exact p.2 (.inr (.inr (by omega)))
  · intro j e q; have := (hitLow g.toRange (by omega) e).mp q; omega
  intro j e q t l u v
  have := (hitLow g.toRange (by omega) e).mp q
  have := (hitHigh g.toRange (by omega) (by omega) l u).mp v
  omega

theorem Arc.test (g : Frame a c r d) (s : Arc a c d P) (h : i<d) :
    goodAt a c (triple a) P i ↔ signal a r P i := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven
  have p := s.full i h
  have k := bd (a:=a) (by omega) p c
  have := s.weight
  have e := Arc.after g s h
  rw [goodAt,and_iff_right p,wings g e,
      and_iff_right (mt (sameGuard g (.inl (by omega))).mp s.guard),criterion,
      or_iff_right (show ¬even a r (cut a c P i) by unfold even; omega),
      finalOdd,leftAfter g.toRange (by omega) (by omega),rightAfter g.toRange (by omega) (by omega)]
  constructor
  · rintro ⟨v,u,b,j,l,w,o⟩
    have z := (hitLow g.toRange (by omega) l.1).mp l.2.1
    have t := (hitHigh g.toRange (by omega) (by omega) w.1 w.2.1).mp w.2.2.1
    refine ⟨⟨v,u⟩,b,j,⟨l.1,z.1,?_⟩,⟨w.1,w.2.1,t.1,?_⟩,by omega⟩
    · intro y b' d'
      exact l.2.2 y b' ((hitLow g.toRange (by omega) (by have := l.1; omega)).mpr ⟨d',by omega⟩)
    intro y k' e' d'
    exact w.2.2.2 y k' e' ((hitHigh g.toRange (by omega) (by omega)
      (by have := w.1; omega) e').mpr ⟨d',by omega⟩)
  rintro ⟨⟨v,u⟩,b,j,l,w,o⟩
  obtain ⟨y,_,lo,q⟩ := popPoint (show left a P i≠0 by omega)
  obtain ⟨z,hi,kz,t⟩ := popPoint (show right a r P i≠0 by omega)
  have := l.le q
  have : z≤j := Nat.le_of_not_gt fun n => w.2.2.2 z n kz t
  refine ⟨v,u,b,j,⟨l.1,?_,fun z k e => l.2.2 z k e.1⟩,
    ⟨w.1,w.2.1,?_,fun z k e v => w.2.2.2 z k e v.1⟩,by omega⟩
  · exact (hitLow g.toRange (by omega) l.1).mpr ⟨l.2.1,by omega⟩
  exact (hitHigh g.toRange (by omega) (by omega) w.1 w.2.1).mpr ⟨w.2.2.1,by omega⟩

#print axioms Arc.test

end
end EvenH
