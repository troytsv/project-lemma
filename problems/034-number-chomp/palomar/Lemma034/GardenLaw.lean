module

public import Lemma034.GardenMoves

@[expose] public section

namespace Chomp.Garden
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V A B C D E F G H W L P Q : Pool} {m N x y p q i j k z t h a b : Nat}
variable {X M : Pool} {f : Nat → Nat}
namespace Deck
variable (d : Deck S V W C D X M N f)
include d

theorem once (g : Numerical S m) (r : Flow S U V W C D E M N f)
    (a : M x) (p : Spare S U x) :
    Spare S (remove S U x) (f x) :=
  (d.mate r a p).stays g r.mark.d ⟨p.1.2,p.1.1.1.2⟩ (d.twins _ a).2.1

theorem twice (g : Numerical S m) (r : Flow S U V W C D E M N f)
    (a : M x) (p : Spare S U x) :
    Flow S (Cut S U x (f x)) V W C D E M N f := by
  refine ⟨(r.mark.keep g p).keep g (d.once g r a p),fun i h => r.inc _ h.1.1,
    r.odd,?_⟩
  intro i t e
  have q := (d.extra _ (d.twins _ t).1).1.1
  have y := (d.extra _ (d.twins _ a).1).1.1
  refine ⟨⟨r.mates i t e.1.1,?_⟩,?_⟩
  · intro c
    have h : i=f x := (d.twins i t).2.2.1.symm.trans (congrArg f (under q p.1.1.1 c))
    exact e.2 (h.symm ▸ refl g (f x))
  intro c
  have h : i=x := (d.twins i t).2.2.1.symm.trans
    ((congrArg f (under q y.1 c)).trans (d.twins x a).2.2.1)
  exact e.1.2 (h.symm ▸ refl g x)

theorem quiet (g : Numerical S m) (a : M x) : live (Cut S U x (f x)) X=live U X := by
  rw [Cut,d.unchanged g (d.twins _ a).1,d.unchanged g a]

theorem law (g : Numerical S m) (r : Flow S U V W C D E M N f) :
    Losing S U ↔ cold S N (live U X) E := by
  generalize eq : num N U=k
  induction k using Nat.strongRecOn generalizing U E with
  | ind k ih =>
    have v := r.mark
    have move {p : Nat} (b : live U X p) (h : num N (remove S E p)%2=1) :
        Losing S (remove S U p) ↔ cold S N (gone (live U X) p) (remove S E p) := by
      have u := d.see b
      rw [ih _ (Nat.lt_of_lt_of_eq (v.d.size g ⟨b.2,u.1.1.2⟩) eq)
        (d.push g r b.1 h) rfl,d.read g u.1.1]
    rw [cold_rule,v.d.play g]
    constructor
    · rintro l ⟨x,_,b,h,c⟩
      exact l ⟨x,⟨b.2,(d.see b).1.1.2⟩,(move b h).mpr c⟩
    rintro l ⟨x,u,t⟩
    rcases d.sift g v r.inc r.odd u t with ⟨b,h⟩|⟨a,p⟩
    · exact l ⟨x,v.d.bd u.1,b,h,(move b h).mp t⟩
    have s := d.once g r a p
    have y : safe (remove S U x) (f x) := ⟨s.1.2,s.1.1.1.2⟩
    apply losing_excludes t _ y
    have z := Nat.lt_trans ((v.d.cut g x).size g y) (v.d.size g u)
    apply (ih _ (Nat.lt_of_lt_of_eq z eq) (d.twice g r a p) rfl).mpr
    rwa [d.quiet g a,cold_rule]

theorem start (g : Numerical S m) : Losing S V ↔ cold S N X C := by
  rw [d.law g d.base,d.initial]

end Deck

end Chomp.Garden
