import NearLineMiddleFringeIsleDone
import NearLineMiddlePassFlexRun
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Fold Switch

structure LiftFour (a c : Nat) (P : Board) : Prop extends Flex a c (a-4) P where
  z : ¬P (3*a-3)
  y : ¬P (3*a-2)
  x : P (3*a-1)
  gap : ¬P (3*a)
  tip : P (4*a-5)

theorem LiftFour.dropD (s:Size a c) (f:LiftFour a c P) (l:3*a<z) (d:z<3*a+(c-2)) :
    LiftFour a c (cut a c P z):=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  exact ⟨f.isleMark s (by omega) d,fun p=>f.z p.1,fun p=>f.y p.1,
    survives f.x (by omega) (by omega),fun p=>f.gap p.1,survives f.tip (by omega) (by omega)⟩

theorem LiftFour.dropTop (s:Size a c) (f:LiftFour a c P) :
    Deck a c (a-4) (cut a c P (4*a-5)):=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  refine ⟨⟨f.toFrame.keep (by omega),f.lo,f.hi,f.odd,
    fun _ l t=>survives (f.fullB _ l t) (by omega) (by omega),
    fun _ l t=>⟨fun p=>(f.fullC _ l t).mp p.1,
      fun h=>survives ((f.fullC _ l t).mpr h) (by omega) (by omega)⟩,
    fun _ l t y=>survives (f.fullD _ l t y) (by have :=y rfl;omega) (by have :=y rfl;omega)⟩,
    fun p=>f.z p.1,fun p=>f.y p.1,fun p=>f.gap p.1,fun p=>f.pin p.1,
    fun _ p=>p.2 (.inl rfl),fun _ p=>f.roof _ p.1⟩

theorem noBadAt (s:Size a c) (e:∀ z,3*a<z → z<3*a+(c-2) → (Q z ↔ P z)) (ns:¬Bad a c P) :
    ¬Bad a c Q:=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  rintro ⟨q,v,l,o,b,h,m,w,d⟩
  apply ns
  rw [popEq (Q:=P) (fun z t u=>e _ (by omega) u)] at w
  refine ⟨q,v,l,o,b,h,m,w,?_⟩
  rcases d with d|⟨g,d⟩
  · exact .inl (fun z l v=>(e _ (by omega) (by omega)).symm.trans (d z l v))
  exact .inr ⟨g,fun z l v=>(e _ (by omega) (by omega)).symm.trans (d z l v)⟩

theorem LiftFour.endPair (s:Size a c) (dl:DryLaw a c) (f:LiftFour a c P)
    (e:pop P (3*a+1) (3*a+(c-2))%2=1) (ns:¬Bad a c P) :
    Band.pair a c P (4*a-5) (3*a-1):=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  let Q:=duo a c P (4*a-5) (3*a-1)
  have eq:∀ z,3*a<z → z<3*a+(c-2) → (Q z ↔ P z):=fun _ _ _=>duoSame
    (by omega) (by omega) (by omega) (by omega)
  apply both f.tip f.x (by omega) (by omega) (by omega)
  exact dl ((f.dropTop s).collapse s (by omega) (by omega)) f.wide
    (fun p=>p.2 (.inl rfl)) (by change pop Q _ _%2=1;rw [popEq (Q:=P) (fun z l d=>eq _ (by omega) d)];exact e)
    (noBadAt s eq ns)

end
end NearPass.Index
