import LastCutPair
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t b r l u v w p x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

namespace LastCut

namespace Pair

theorem freeEdge (e : Edge a c m) (v : r≤2) (u : loose m r x) :
    6*m<x ∧ x<10*m ∧ (r≠1 → x<9*m) := by
  have := e.small
  unfold loose at u
  omega

theorem single (e : Edge a c m) (hr : r≤2) (p : P x) (k : loose m r x) :
    pop (pool m r (cut a c P x)) 0 (10*m)+1 = pop (pool m r P) 0 (10*m) := by
  have := e.eq; have := e.small
  have := freeEdge e hr k
  apply popDrop (x:=x) (by omega) (by omega) ⟨p,k⟩
  intro z _ v
  unfold pool cut D
  exact ⟨fun ⟨⟨b,d⟩,s⟩=>⟨⟨b,s⟩,by omega⟩,fun ⟨⟨b,s⟩,d⟩=>⟨⟨b,by omega⟩,s⟩⟩

theorem exchange (h : Pair a c m r p P) (e : Edge a c m) (px : P x) (k : loose m r x) :
    ∃ y, cut a c P x y ∧ Pair a c m r p (duo a c P x y) := by
  have := e.eq; have := e.small; have := h.gap
  have hx:=freeEdge e h.range k
  obtain ⟨y,_,_,⟨py,ky⟩,ne⟩:=popOther (x:=x) (by omega) (by omega) ⟨px,k⟩ h.even
  have hy:=freeEdge e h.range ky
  have q : cut a c P x y := ⟨py,by unfold D;omega⟩
  refine ⟨y,q,(h.cur.cutAt (Nat.zero_le x)).cutAt (Nat.zero_le y),h.range,h.gap,?_,
    fun a b=>h.edge a b.1.1,?_,?_,fun z b=>h.cap _ b.1.1,?_,?_⟩
  · exact fun z v t=>⟨⟨h.fill z v t,by unfold D;omega⟩,by unfold D;omega⟩
  · unfold loose at k ky
    exact fun z l u=>⟨⟨h.strip z l u,by unfold D;omega⟩,by unfold D;omega⟩
  · unfold loose at k ky
    exact fun z l u=>⟨⟨h.tips z l u,by unfold D;omega⟩,by unfold D;omega⟩
  · intro t v
    rw [popEq (Q:=P) (P:=duo a c P x y) (l:=a) (r:=6*m-2+t)
      (fun z _ w=>⟨fun b=>b.1.1,fun b=>⟨⟨b,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
    exact h.row _ v
  · have := single e h.range px k
    have := single e h.range q ky
    have := h.even
    unfold duo;omega

theorem step (h : Pair a c m r p P) (e : Edge a c m) (px : P x)
    (d : r≠1) (k : 5*m+1<x) (l : x<p) (o : x%2=1) :
    cut a c P x (x-1) ∧ Pair a c m r (x-1) (duo a c P x (x-1)) := by
  have := e.eq; have := e.small; have := e.cm; have := e.odd; have := h.gap
  have q : cut a c P x (x-1) := ⟨h.fill _ (by omega) (by unfold coast;omega),by unfold D;omega⟩
  refine ⟨q,(h.cur.cutAt (Nat.zero_le x)).cutAt (Nat.zero_le _),h.range,by omega,?_,
    fun b=>False.elim (d b),?_,?_,?_,?_,?_⟩
  · exact fun z v t=>⟨⟨h.fill z (by omega) t,by unfold D;omega⟩,by unfold D;omega⟩
  · exact fun z u v=>⟨⟨h.strip z u v,by unfold D;omega⟩,by unfold D;omega⟩
  · intro z u v
    have :=h.range
    exact ⟨⟨h.tips z u (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  · intro z b
    have := h.cap _ b.1.1
    have := b.2
    unfold D at this; omega
  · intro t v
    have := popDrop (Q:=cut a c P x) (l:=a) (r:=6*m-2+t) (by omega) (by omega) px
      (fun z a b=>and_congr_right fun _=>by unfold D;omega)
    have := popDrop (Q:=duo a c P x (x-1)) (l:=a) (r:=6*m-2+t) (by omega) (by omega) q
      (fun z a b=>and_congr_right fun _=>by unfold D;omega)
    have := h.row t v;omega
  · rw [popEq (Q:=pool m r P) (P:=pool m r (duo a c P x (x-1))) (l:=0) (r:=10*m)]
    · exact h.even
    intro z _ _
    refine ⟨fun b=>⟨b.1.1.1,b.2⟩,?_⟩
    rintro ⟨b,t⟩
    have := freeEdge e h.range t
    exact ⟨⟨⟨b,by unfold D;omega⟩,by unfold D;omega⟩,t⟩

end Pair

end LastCut
end
end EvenG.LastFront
