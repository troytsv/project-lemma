import TiltLastOdd
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace Tilt
open UpperShelf
open Screen.Coast
variable {a c k m n r i j l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 4200000



theorem Rich.dark (s : Bounds a c k m) (u : Rich a c k m j P)
    (dark : ¬P (4*a-3)) : Loss a c off (poke a c m P) := by
  have :=s.l;have :=s.sum;have :=s.offset;have :=s.w;have :=u.lead.low
  have g : Deck a c k m (poke a c m P) := by
    refine ⟨(u.f.keep s.toSize (by omega : 2*a≤3*a-2)).keep s.toSize (by omega),
      fun _ p=>u.cap _ p.1.1,(u.pokeEq s (by omega)).mpr ⟨u.q,by omega,by omega⟩,
      fun p=>u.lead.first _ (by omega) (by omega) p.1.1,?_,?_,?_⟩
    · intro i r;rw [u.pokeEq s (by omega),u.row _ (by omega) (by omega)];omega
    · intro i l r;exact (u.pokeEq s (by omega)).mpr ⟨u.tail i l r,by omega,by omega⟩
    intro i l r p
    rcases (show i=m ∨ i=m-1 ∨ i=m-2 by omega) with e|e|e
    · subst i;exact u.top p.1.1
    · rw [e] at p;exact u.pen p.1.1
    rw [show 3*a+k+i=4*a-3 by omega] at p;exact dark p.1.1
  apply g.drop s true
  · intro i l r;rw [u.pokeEq s (by omega),and_iff_right (u.mid _ l r)];simp;omega
  have e : lo a (poke a c m P) m=lo a P m := by
    apply holeEq;intro z b h;rw [u.pokeEq s (by omega)];apply and_iff_left;omega
  have d : hi a k (poke a c m P) m=hi a k P m := by
    apply holeEq;intro z b h;rw [u.pokeEq s (by omega)];apply and_iff_left;omega
  change (lo a (poke a c m P) m+hi a k (poke a c m P) m)%2=0
  rw [e,d];exact u.parity
#print axioms Rich.dark

end Tilt
end
end Screen.DuoPass.FifthHigh

