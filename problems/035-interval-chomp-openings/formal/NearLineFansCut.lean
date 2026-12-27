import NearLineFansRow
import NearLineFansEnter
import NearLineMiddlePassCommon
namespace NearPass.Fans
open Interval NearRim
noncomputable section
variable {a c n m t x y i j l r z b h p k' u v w : Nat} {P Q : Board}
set_option maxHeartbeats 1500000
set_option maxRecDepth 4200

open Index.Early Band

theorem cutOfNose (s : Size a c) (law : NoseLaw a c) (pr : Anchor.Pen.Law a c) : CloseCut a c := by
  have f:=common s
  exact completed s ⟨fun h l u=>h.bRow s f l u,fun h u=>h.nearC s law pr f.lo u,
    fun h l u=>h.highC s f.pt l u,fun h=>h.firstX s f.mid,
    fun h l u=>h.lowD s f.mid l u,fun h l u=>h.highD s f.pt l u⟩

#print axioms cutOfNose

end
end NearPass.Fans
