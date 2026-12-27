import CrestPassMidGround
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000
variable (s : Bounds a c k m) (h : Path a c k m j P)
include s h

theorem Path.stop : Loss a c off (duo a c P (5*a+1) (3*a+2)):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have r:=h.ridge s
  let R:=duo a c P (5*a+1) (3*a+2)
  have t(z) (l:4*a+k+3≤z) (u:z≤5*a):R z:=
    ⟨⟨h.tail s (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  refine Stop.loss (P:=R) s (CrestPass.kept s.toSize r.room (by omega) (by omega))
    ?_ ⟨⟨r.head,by unfold D;omega⟩,by unfold D;omega⟩ ?_ (t _ (by omega) (by omega)) ?_
  · intro j u;unfold R duo cut;rw [and_iff_right (h.f.haveAt _ (by omega) (by omega))]
    unfold D;omega
  · intro z p;have :=r.top _ p.1.1;have g:=p.1.2;have v:=p.2;unfold D at g v;omega
  rw [popfull (by intro z l u;exact t z l (by omega))];omega

theorem Path.solid : Solid a c k m (duo a c P (5*a) (6*a-1)):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let R:=duo a c P (5*a) (6*a-1)
  have f:Room a c (4*a+1) R:=⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
    fun z l u=>⟨⟨h.f.haveAt _ l u,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have cap(z)(q:R z):z≤5*a+1:=by
    by_cases b:4*a≤z
    · have g:=(h.shape z b).mp q.1.1;have w:=q.2;have v:=q.1.2;unfold middle at g;unfold D at v w;omega
    omega
  have eq(z)(l:4*a+m≤z)(u:z<5*a):R z:=
    ⟨⟨h.tail s l (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have r:=h.ridge s
  have skin:Skin a c k m R:=⟨⟨f,fun z p l=>by have :=cap _ p;omega⟩,
    ⟨⟨r.head,by unfold D;omega⟩,by unfold D;omega⟩,fun p=>r.miss p.1.1,
    ⟨⟨h.tail s (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩⟩
  exact plain s skin cap (fun p=>p.1.2 (.inl rfl))
    (by rw [popEq (Q:=P) (by intro z l u;rw [duo_eq];apply and_iff_left;unfold Gone D;omega)]
        exact r.odd s) (x:=5*a)
    (fun z l u=>iff_of_true (eq z (by omega) u) (by omega))
    (screenLast s skin.toLand (fun z l u=>eq z (by omega) (by omega)))

#print axioms Path.stop
#print axioms Path.solid

end
end Screen.DuoPass.Middle
