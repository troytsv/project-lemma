module

public import Lemma034.GardenBit

@[expose] public section

namespace Chomp.Garden
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V A B C D E F G H W L P Q : Pool} {m N x y p q i j k z t h a b : Nat}
namespace Split
variable (v : Split S U A B N)
include v

theorem strike (g : Numerical S m) (w : EqualKind S A B N) (u : A x) :
    Soon S (remove S U x) N := by
  have := target_move g v.d v.row v.lo u
  have := w.first
  exact (v.topL g u).flip.erase g w.swap.first (by omega)

theorem cutOdd (g : Numerical S m) (w : EqualKind S A B N) (u : support S A x) :
    Soon S (remove S U x) N ∨ back S (remove S U x) N := by
  have z := v.cutL g u
  by_cases e : num N (remove S A x)%2=0
  · exact .inl (z.flip.erase g w.swap.first e)
  rcases w with p|p
  · exact False.elim (e (p.1.2 x u))
  have f := p.1.2.1 x u (by omega)
  have l := visible v.d v.lo u
  obtain ⟨j,c,d,b⟩ := p.2.2.2
    ((num N (low S U)+num N (support S (remove S A x)))%2) (by omega)
  have s := visible z.d z.ro c
  have := v.d.lost g l
  have := z.d.lost g s
  refine .inr ⟨j,⟨s.2,s.1.1.2⟩,_,_,(z.flip.cutL g c).flip,?_,.inl ⟨f,d⟩⟩
  unfold sameBit
  omega

theorem prepare (g : Numerical S m) (h : sameBit S U A B N)
    (w : EqualKind S A B N) (u : safe U x) :
    Soon S (remove S U x) N ∨ back S (remove S U x) N := by
  by_cases t : Atom S x
  · by_cases r : underTop S A x
    · exact v.cutOdd g w ⟨t,r⟩
    by_cases q : underTop S B x
    · exact v.flip.cutOdd g w.swap ⟨t,q⟩
    exact .inr (v.duet g h w ⟨⟨t,u.1⟩,r,q⟩)
  left
  rcases (v.both x).mp ⟨u,t⟩ with p|p
  · exact v.strike g w p
  exact v.flip.strike g w.swap p

end Split

theorem tied_win (g : Numerical S m) (u : Tied S U N) : Losing S U := by
  generalize eq : num N U=k
  induction k using Nat.strongRecOn generalizing U with
  | ind k ih =>
    obtain ⟨A,B,v,h,w⟩ := u
    apply Losing.make
    intro i a
    rcases v.prepare g h w a with ⟨p,b,r⟩|⟨p,b,r⟩
    · exact ⟨p,b,green_win g r⟩
    exact ⟨p,b,ih _ (Nat.lt_of_lt_of_eq
      (Nat.lt_trans ((v.d.cut g i).size g b) (v.d.size g a)) eq) r rfl⟩

theorem guard_ok (g : Numerical S m) (v : Split S U A B N)
    (h : sameBit S U A B N) (u : EqualKind S A B N) : Losing S U :=
  tied_win g ⟨A,B,v,h,u⟩

end Chomp.Garden
