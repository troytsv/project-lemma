import NearLineMiddleFringeFlexBound
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Anchor.Reserve Switch
namespace Flex

theorem liftMove (m: ∀ z,2*a+k a c≤z → z<3*a → P z → D a c x z ∨ D a c y z)
    (h:goodAt a c off (cut a c (trimF a c P) x) y) : won a c (cut a c P x) :=by
  apply Hall.done (show cut a c P x y from ⟨h.1.1.1,h.1.2⟩)
  change Loss a c off (duo a c P x y)
  have eq : trimF a c (duo a c P x y)=duo a c P x y:=by
    apply trimGone
    intro z b v p
    rw [duoEq] at p
    exact (m _ b v p.1).elim p.2.1 p.2.2
  rw [←eq,trimDuo]
  exact h.2

theorem Arc.oddC (s : Size a c) (f : Arc a c r u P)
    (o:r%2=1) (l:0<i) (d:i<r) : won a c (cut a c P (2*a+i)):=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.pos;have :=f.top
  obtain ⟨x,b,v,g⟩ : ∃ x,a+(c-1)≤x∧x≤a+k a c+2∧goodAt a c off (cut a c (trimF a c P) (2*a+i)) x:=by
    by_cases e:i%2=0
    · exact boundedevenCMove s (Table.prot s) f.stage.toPanel o l d e
    exact boundedoddCMove s (lowLaw s) (Table.highRule s) (common s).hall (Table.shortRule s)
      (Table.prot s) (Table.double s) (Table.origin s) f.stage.toPanel o l d (by omega)
  apply liftMove _ g
  intro z h j p;have :=f.far _ h j p
  unfold D;omega

end Flex
end
end NearPass.Index
