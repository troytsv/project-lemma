import CrestPassMidPath
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000
open FifthHigh

theorem separate (s:Bounds a c k m) (l:4≤j) (u:j≤m-2)
    (low:∀z,4*a+1≤z → z<4*a+m → (P z ↔ z≠4*a+2 ∧ z≠4*a+j ∧ z≠4*a+(m-1)))
    (skip:¬P (4*a+k+3))
    (up:∀z,4*a+k+3<z → z<5*a → (P z ↔ z≠4*a+k+(j+1))) : Fork.Separate a k m P:=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  intro i b g
  unfold Fork.xs Fork.tail
  by_cases v:i=1
  · left;rw [pop0 (by intros;omega)]
  by_cases v:i=2
  · right
    rw [Rim.popAdd _ (j:=4*a+k+3+1) (by omega) (by omega),
      pop0 (by intro z l u p;obtain rfl : z=4*a+k+3:=(by omega);exact skip p),Nat.zero_add]
    have t:=oneOut (P:=P) (l:=4*a+k+3+1) (r:=5*a) (x:=4*a+k+(j+1))
      (by omega) (by omega) (by intro z l u;rw [up _ (by omega) u])
    omega
  by_cases v:i=m
  · right;rw [pop0 (by intros;omega)]
  by_cases t:i≤j
  · have p:=oneOut (P:=P) (l:=4*a+1) (r:=4*a+i) (x:=4*a+2) (by omega) (by omega)
      (by intro z l u;rw [low _ l (by omega)];omega)
    have q:=oneOut (P:=P) (l:=4*a+k+i+1) (r:=5*a) (x:=4*a+k+(j+1)) (by omega) (by omega)
      (by intro z l u;rw [up _ (by omega) u])
    omega
  have p:=twoOut (P:=P) (l:=4*a+1) (r:=4*a+i) (x:=4*a+2) (y:=4*a+j)
    (by omega) (by omega) (by omega) (by omega) (by omega)
    (by intro z l u;rw [low _ l (by omega)];omega)
  rw [popfull (l:=4*a+k+i+1) (by intro z l u;rw [up _ (by omega) u];omega)]
  omega

theorem Path.bank (s:Bounds a c k m) (h:Path a c k m j P) :
    Bank a c k m (duo a c P (5*a-m+2) (5*a-m+j)):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.l;have :=h.u
  let R:=duo a c P (5*a-m+2) (5*a-m+j)
  have q(z)(l:4*a≤z):R z ↔ (z≤5*a+1 ∧ z≠4*a+2 ∧ z≠4*a+j ∧ z≠4*a+(m-1) ∧
      z≠4*a+k+3 ∧ z≠4*a+k+(j+1)):=by
    unfold R;rw [duo_eq,h.shape _ l];unfold middle Gone D;omega
  have r:=h.ridge s
  have f:Room a c (4*a+1) R:=⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
    fun z l u=>⟨⟨h.f.haveAt _ l u,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have total:pop R (4*a+1) (5*a)%2=0:=by
    have d:=dropTwo (a:=a) (c:=c) (l:=4*a+1) (b:=5*a) (x:=5*a-m+2) (y:=5*a-m+j)
      (h.tail s (by omega) (by omega)) (h.tail s (by omega) (by omega)) (by omega)
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
    have :=r.sum;unfold R;omega
  have cap(z)(p:R z):z≤5*a+1:=by
    by_cases b:4*a≤z
    · have :=(q _ b).mp p;omega
    omega
  change Bank _ _ _ _ R
  refine ⟨⟨⟨f,fun z p l=>by have :=cap _ p;omega⟩,?_,fun p=>r.miss p.1.1,?_,total,?_⟩,cap,?_,
    ?_,?_,?_,?_,?_,?_⟩
  · rw [q _ (by omega)];omega
  · rw [q _ (by omega)];omega
  · unfold Fork.xs;rw [popEq (Q:=P) (by intro z l u;unfold R;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
    exact r.pre
  · rw [q _ (by omega),q _ (by omega)];omega
  · rw [q _ (by omega)];omega
  · rw [q _ (by omega)];omega
  · rw [q _ (by omega)];omega
  · rw [q _ (by omega)];omega
  · unfold Fork.tail
    have t:=oneOut (P:=R) (l:=4*a+k+3+1) (r:=5*a) (x:=4*a+k+(j+1))
      (by omega) (by omega) (by intro z l u;rw [q _ (by omega)];omega)
    omega
  exact separate s h.l h.u (by intro z l u;rw [q _ (by omega)];omega)
    (by rw [q _ (by omega)];omega) (by intro z l u;rw [q _ (by omega)];omega)

#print axioms Path.bank

end
end Screen.DuoPass.Middle
