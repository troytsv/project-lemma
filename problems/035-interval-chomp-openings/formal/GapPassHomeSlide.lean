import GapPassHomeColumn
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace Shade
open ZeroRead
open ZeroRead.Spur

theorem twice (l:3*a<x) (u:x≤4*a) (h:P x) (v:3*a<y) (w:y≤4*a)
    (g:cut a c P x y) (d:hs a P%2=1):hs a (duo a c P x y)%2=1:=by
  unfold hs duo at *
  rw [←Narrow.toggle v w g c,←Narrow.toggle l u h c];omega

variable (s:Bounds a c k n) (p:RailQ a c k n i P)
include s p

theorem RailQ.slide (h:P (3*a+t)) (l:3≤t) (u:t<i) (e:t%2=1)
    (base:∀ z,z<t → P (3*a+z))
    (top:∀ z,4*a<z → z<4*a+t → P z):
    cut a c P (3*a+t) (3*a+(t-1)) ∧ Column a c k n i (t-1) (duo a c P (3*a+t) (3*a+(t-1))):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=p.pref.il;have :=p.u
  let T:=duo a c P (3*a+t) (3*a+(t-1))
  have eq (z) (r:z≤a):T (3*a+z) ↔ P (3*a+z) ∧ z≠t ∧ z≠t-1:=by
    unfold T duo cut D;rw [and_assoc];exact and_congr_right fun _=>by omega
  have up (z) (v:i≤z) (w:z≤a):T (3*a+z) ↔ P (3*a+z):=by
    rw [eq _ w,and_iff_left (by omega)]
  have py:cut a c P (3*a+t) (3*a+(t-1)):=⟨base _ (by omega),by unfold D;omega⟩
  have low (z) (v:z<t-1):T (3*a+z):=(eq _ (by omega)).mpr ⟨base _ (by omega),by omega⟩
  refine ⟨py,⟨kept s.toSize p.f (by omega) (by omega),low 0 (by omega),low 1 (by omega),
    ⟨p.pref.il,p.pref.ie,(up _ (by omega) (by omega)).mpr p.pref.tip,?_⟩,
    p.u,?_,fun g=>p.absent g.1.1,(up _ (by omega) (by omega)).mpr p.last,
    twice (by omega) (by omega) h (by omega) (by omega) py p.e,fun z g=>p.cap z g.1.1,
    p.branch.same s p.u (fun z l r=>up _ (by omega) r)⟩,by omega,low,?_⟩
  · intro z l r b
    change T (3*a+z) ↔ T (3*a+(z+1))
    rw [eq _ (by omega),eq _ (by omega),p.pref.pair _ l r b]
    exact and_congr_right fun _=>by omega
  · obtain ⟨y,m⟩:=p.mid
    exact ⟨y,fun z l r d=>(up _ (by omega) (by omega)).mpr (m _ l r d)⟩
  intro z v
  constructor
  · intro g;have :=p.cap z g.1.1;have :=g.2;unfold D at this;omega
  intro w;exact ⟨⟨top _ v (by omega),by unfold D;omega⟩,by unfold D;omega⟩
#print axioms RailQ.slide
end Shade
end
end Screen.DuoPass.Film
