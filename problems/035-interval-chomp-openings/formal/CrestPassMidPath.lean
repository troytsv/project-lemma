import CrestPassMidBankLoss
import DuoPassMid
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000
open FifthHigh

structure Path (a c k m j : Nat) (P : Board) : Prop where
  l : 4≤j
  u : j≤m-2
  f : Room a c (4*a+1) P
  shape : ∀ z, 4*a≤z → (P z ↔ middle a m j z)

theorem path (s : Bounds a c k m) (l:4≤j) (u:j≤m-2) : Path a c k m j (upon a c (middle a m j)):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=s.odd
  have p : Params a c (k+1) m:=⟨⟨by omega,by omega,by omega,by omega⟩,
    by omega,by omega,by omega,by omega,by omega⟩
  refine ⟨l,u,frontRoom s.region (by omega) (midClosed p s.l l u).valid,?_⟩
  intro z g;apply and_iff_left;rw [show z=2*a+(z-2*a) by omega]
  exact fullAfter (complete p) (by omega) _

theorem twoOut {l r:Nat} (u:l≤x) (v:x<r) (g:l≤y) (h:y<r) (d:x≠y)
    (q:∀ z,l≤z → z<r → (P z ↔ z≠x ∧ z≠y)) : pop P l r+2=r-l:=by
  have t:=Narrow.sumPop P l r
  rw [Incline.double u v g h d (by intro z l u;rw [q _ l u];omega)] at t;omega

theorem oneOut {l r:Nat} (u:l≤x) (v:x<r)
    (q:∀ z,l≤z → z<r → (P z ↔ z≠x)) : pop P l r+1=r-l:=by
  have t:=Narrow.sumPop P l r
  rw [popSingle u v (by rw [q _ u v];omega) (by intro z l u;rw [q _ l u];omega)] at t;omega

variable (s : Bounds a c k m) (h : Path a c k m j P)
include s h

theorem Path.short : pop P (4*a+3) (4*a+m)%2=1:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.l;have :=h.u
  have g:=twoOut (P:=P) (l:=4*a+3) (r:=4*a+m) (x:=4*a+j) (y:=4*a+(m-1))
    (by omega) (by omega) (by omega) (by omega) (by omega) (by
      intro z l u;rw [h.shape z (by omega)];unfold middle;omega)
  omega

theorem Path.tail (l:4*a+m≤z) (u:z≤5*a+1) : P z:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.l;have :=h.u;rw [h.shape _ (by omega)];unfold middle;omega

theorem Path.ridge : Ridge a c k m P:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=s.odd;have :=h.l;have :=h.u
  have e:pop P (4*a+1) (4*a+m)%2=0:=by
    rw [Rim.popAdd _ (j:=4*a+3) (by omega) (by omega),show 4*a+3=4*a+2+1 by omega,
      grow _ (by omega),bit0 (show ¬P (4*a+2) by rw [h.shape _ (by omega)];unfold middle;omega),
      show 4*a+2=4*a+1+1 by omega,grow _ (by omega),bit1 (show P (4*a+1) by rw [h.shape _ (by omega)];unfold middle;omega),
      pop0 (by intros;omega)]
    rw [show 4*a+1+1+1=4*a+3 by omega];have :=h.short s;omega
  refine ⟨⟨h.f,?_⟩,?_,?_,?_,?_,e⟩
  · intro z p l;rw [h.shape _ (by omega)] at p;unfold middle at p;omega
  · rw [h.shape _ (by omega)];unfold middle;omega
  · rw [h.shape _ (by omega)];unfold middle;omega
  · rw [h.shape _ (by omega)];unfold middle;omega
  rw [Rim.popAdd _ (j:=4*a+m) (by omega) (by omega),
    popfull (l:=4*a+m) (by intro z l u;exact h.tail s l (by omega))]
  omega

theorem Path.draw : Draw a c k m P:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have r:=h.ridge s
  exact ⟨⟨r.toLand,r.head,r.miss,h.tail s (by omega) (by omega)⟩,
    .inl (h.tail s (by omega) (by omega)),by
      rw [popfull (by intro z l u;exact h.tail s (by omega) (by omega))];omega⟩

#print axioms path
#print axioms Path.draw

end
end Screen.DuoPass.Middle
