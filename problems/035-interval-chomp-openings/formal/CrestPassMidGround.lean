import CrestPassMidBankStart
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000
variable (s : Bounds a c k m) (h : Path a c k m j P)
include s h

theorem Path.lane (l:4*a+3≤x) (u:x<4*a+m) (p:P x) :
    Final.Lane a c m (duo a c P x (6*a+1)):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.l;have :=h.u
  let R:=duo a c P x (6*a+1)
  have f:Room a c (4*a+1) R:=⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
    fun z l u=>⟨⟨h.f.haveAt _ l u,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have q (z) (l:4*a≤z):R z ↔ ((z≤5*a+1 ∧ z≠4*a+2 ∧ z≠4*a+(m-1) ∧ z≠4*a+j ∧ z≠x) ∨ z=6*a-1):=by
    unfold R;rw [duo_eq,h.shape _ l];unfold middle Gone D;omega
  change Final.Lane _ _ _ R
  refine ⟨f,?_,?_,?_,?_,?_,?_⟩
  · rw [q _ (by omega)];omega
  · rw [q _ (by omega)];omega
  · intro z l u;rw [q _ (by omega)];omega
  · rw [q _ (by omega)];omega
  · intro z p;by_cases t:4*a≤z
    · rw [q _ t] at p;omega
    omega
  have d:=popDrop (Q:=R) l u p (by
    intro z l u;unfold R;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega)
  have :=h.short s;omega

theorem Path.root (l:4*a+m≤x) (u:x<5*a) (v:x≠5*a-m+2) : Answer a c P x (4*a):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  let Q:=cut a c P (6*a+1)
  have eq (z) (u:z<6*a):Q z ↔ P z:=and_iff_left (by unfold D;omega)
  have r:=h.ridge s
  have f:Room a c (4*a+1) Q:=⟨h.f.toReady.keep s.toSize (by omega),fun z l u=>
    (eq _ (by omega)).mpr (h.f.haveAt _ l u)⟩
  have b:Ridge a c k m Q:=⟨⟨f,fun z p u=>r.top _ p.1 u⟩,(eq _ (by omega)).mpr r.head,
    fun q=>r.miss q.1,(eq _ (by omega)).mpr r.third,
    by rw [popEq (Q:=P) (by intro z l u;exact eq _ (by omega))];exact r.sum,
    by unfold FifthHigh.Fork.xs;rw [popEq (Q:=P) (by intro z l u;exact eq _ (by omega))];exact r.pre⟩
  have ans:=b.root s (by omega) u ((eq _ (by omega)).mpr (h.tail s l (by omega)))
    (by
      intro z q d
      by_cases b:4*a≤z
      · have g:=(h.shape z b).mp q.1;have w:=q.2;unfold middle at g;unfold D at d w;omega
      omega)
    (.inl ⟨(eq _ (by omega)).mpr (h.tail s (by omega) (by omega)),by unfold D;omega⟩)
  refine ⟨ans.1.1,⟨ans.2.1.1.1,ans.2.1.2⟩,?_⟩
  have pair:duo a c P x (4*a)=duo a c Q x (4*a):=by
    funext z;apply propext
    exact ⟨fun p=>⟨⟨⟨p.1.1,by have :=p.2;unfold D at this ⊢;omega⟩,p.1.2⟩,p.2⟩,
      fun p=>⟨⟨p.1.1.1,p.1.2⟩,p.2⟩⟩
  rw [pair];exact ans.2.2

#print axioms Path.root
#print axioms Path.lane

end
end Screen.DuoPass.Middle
