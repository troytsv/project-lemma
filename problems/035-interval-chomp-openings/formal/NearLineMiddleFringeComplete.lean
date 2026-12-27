import NearLineMiddleFringeRailDone
import NearLineMiddleSwitchHinge
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem lipLaw (s : Size a c) : LipLaw a c :=by
  intro h i q P u
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=u.lo;have :=u.odd;have :=u.hi;have :=u.iy;have :=u.im;have :=u.iq;have :=u.oq;have :=u.qh
  have n:U a P (c-2)+2=a+(c-2)-a:=Guarded.twoGaps (x:=a+h) (y:=a+(c-3))
    (by omega) (by omega) (by omega) (by intro z b d;rw [u.row _ b (by omega)];omega)
  have e:pop P (a+(c-2)) (2*a)+2=2*a-(a+(c-2)):=by
    by_cases t:i<c-1
    · exact Guarded.twoGaps (x:=a+i) (y:=a+(c-1)) (by omega) (by omega) (by omega)
        (by intro z b d;rw [u.row _ (by omega) d];omega)
    exact Guarded.twoGaps (x:=a+(c-1)) (y:=a+i) (by omega) (by omega) (by omega)
      (by intro z b d;rw [u.row _ (by omega) d];omega)
  apply railLoss s
  refine .inr ⟨h,h,⟨⟨u.toFrame,by omega,u.hi,
    fun z b v=>(u.row _ b (by omega)).mpr (by omega),?_ ,
    fun z b v=>(u.row _ (by omega) (by omega)).mpr (by omega),?_,
    fun z b v=>(u.row _ (by omega) v).mpr (by omega),?_,by omega,u.left,?_,?_⟩,
    u.lo,u.hi,u.odd,u.odd,.inl rfl,?_,
    (u.row _ (by omega) (by omega)).mpr (by omega),?_,?_,?_,?_⟩⟩
  · rw [u.row _ (by omega) (by omega)];omega
  · rw [u.row _ (by omega) (by omega)];omega
  · unfold U at n;unfold above;rw [NearRim.popAdd _ (j:=a+(c-2)) (by omega) (by omega)];omega
  · rw [u.high _ (by omega)];omega
  · intro z p;by_cases b:3*a≤z
    · have :=(u.high _ b).mp p;omega
    omega
  · intro z b v t;rw [u.row _ (by omega) (by omega),u.row _ (by omega) (by omega)];omega
  · rw [u.row _ (by omega) (by omega)];omega
  · intro z b v t;rw [u.row _ (by omega) (by omega),u.row _ (by omega) (by omega)];omega
  · intro z b v t;rw [u.high _ (by omega),u.high _ (by omega)];omega
  intro _;rw [u.high _ (by omega),u.high _ (by omega)];omega

theorem notchLaw (s : Size a c) (sw : Hinge.GuardedLaw a c) : NotchLaw a c :=
  notchFromLip s sw (lipLaw s)

theorem fringeLaw (s : Size a c) : FringeLaw a c :=
  fringe s (Switch.guarded s) (notchLaw s (Switch.guarded s))

#print axioms lipLaw
#print axioms notchLaw
#print axioms fringeLaw

end
end NearPass.Index
