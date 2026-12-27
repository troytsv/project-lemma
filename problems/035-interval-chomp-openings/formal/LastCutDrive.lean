import LastCutBase
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t b r l u v w p x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

namespace LastCut

theorem slice (k : t≤u) (s : ∀ z,l≤z → z<u → (P z ↔ z<t)) :
    pop P l u = t-l := by
  by_cases b : l≤t
  · rw [Gap.add P b k,popfull (fun z g j=>(s z g (by omega)).mpr j),
      pop0 (fun z g j p=>by have :=(s z (by omega) j).mp p;omega),Nat.add_zero]
  · rw [pop0 (fun z g j p=>by have :=(s z g j).mp p;omega)]
    omega

namespace Frame

theorem high (h : Frame a c m P) (e : Edge a c m) (rt : RLaw a c m)
    (k : r<4) (l : 9*m-2+r≤x) (u : x<10*m-2+r) (px : P x)
    (d : pop P a (6*m-2+r)%2=1) (t : pop P (9*m-2+r) (10*m-2+r)%2=1) :
    ∃ i, goodAt a c (wake a (2*m) m) (cut a c P x) i := by
  have := e.eq; have := e.small
  apply h.enable e rt (by omega) k
  · rw [popEq (P:=cut a c P x) (Q:=P) (l:=a) (r:=6*m-2+r) (fun z _ v=>by unfold cut;exact and_iff_left (by unfold D;omega))]
    exact d
  have g:=popDrop (Q:=cut a c P x) l u px
    (fun z a b=>and_congr_right fun _=>by unfold D;omega)
  omega

theorem drive (h : Frame a c m P) (e : Edge a c m) (rt : RLaw a c m)
    (k : r<4) (l : a≤x) (u : x<6*m-2+r) (px : P x)
    (d : pop P a (6*m-2+r)%2=0) (v : t≤x+a)
    (tips : ∀ z,9*m-2+r≤z → z<x+a → (P z ↔ z<t))
    (even : (t-(9*m-2+r))%2=0) :
    ∃ i, goodAt a c (wake a (2*m) m) (cut a c P x) i := by
  have := e.eq; have := e.small; have := e.cm
  apply h.enable e rt l k
  · have g:=popDrop (Q:=cut a c P x) l u px
      (fun z a b=>and_congr_right fun _=>by unfold D;omega)
    omega
  rw [slice (t:=t) (by omega)]
  · exact even
  intro z a' b
  by_cases nz : z<x+a
  · unfold cut
    rw [tips z a' nz, and_iff_left (by unfold D; omega)]
  · exact iff_of_false (fun p=>p.2 (by unfold D;omega)) (by omega)

end Frame

end LastCut
end
end EvenG.LastFront
