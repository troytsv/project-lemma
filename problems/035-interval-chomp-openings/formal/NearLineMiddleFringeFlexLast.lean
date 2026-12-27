import NearLineMiddleFringeFlexEven
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Anchor.Reserve Switch
namespace Flex

theorem Arc.evenLast (s:Size a c) (f:Arc a c r u P) (e:r%2=0) :
    won a c (cut a c P (2*a-1)):=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.pos;have :=f.top
  let Q:=duo a c P (2*a-1) (2*a+(r-1))
  have last:=f.full (2*a-1) (by omega) (by omega)
  have b : ∀ z,z<2*a-1 → (Q z ↔ P z) :=fun z d=>duoSame (by omega) (by omega) (by omega) (by omega)
  have h : ∀ z,a≤z → z<a+r → Q z:=by
    intro z d v;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le d
    exact (b _ (by omega)).mpr (f.front _ (by omega))
  have C : ∀ z,2*a≤z → z<2*a+k a c → (Q z ↔ z<2*a+(r-1)):=by
    intro z d v
    dsimp [Q];rw [duoBefore (by omega) (by omega),f.row _ d v];omega
  have dn : above a Q+1=above a P :=popDrop (by omega) (by omega) last (fun z d v=>by
    dsimp [Q];rw [duoBefore (by omega) (by omega)];exact and_congr_right (fun _=>by omega))
  have :=f.count s
  apply Hall.done (survives ((f.lowC (r-1) (by omega)).mpr (by omega)) (by omega) (by omega))
  apply Pen.ret s (lowLaw s) (Table.highRule s) (Table.double s) (Table.origin s)
    (P:=Q) (b:=r-1) (w:=r+1)
  refine ⟨duoFrame f.toFrame (by omega) (by omega),?_,by omega,by omega,by omega,by omega,
    fun p=>p.1.2 (.inl rfl),h _ (by omega) (by omega),(C _ (by omega) (by omega)).mpr (by omega),
    h _ (by omega) (by omega),fun i l v o=>iff_of_true (h _ (by omega) (by omega)) (h _ (by omega) (by omega)),
    ?_,?_,?_,?_,?_⟩
  · intro z p;have :=f.roof _ p.1.1;have :=p.1.2;unfold D at this;omega
  · have g:¬Q (a+r):=fun p=>f.stage.gap f.top ((trimLo (by omega)).mpr p.1.1)
    unfold U;rw [←Nat.add_assoc,pop,ite_eq_left (show a≤a+r by omega),bit0 g,popfull h];omega
  · have m:H a c Q (r+1)+1=H a c P (r+1):=popDrop (by omega) (by omega) last (fun z d v=>by
      dsimp [Q];rw [duoBefore (by omega) (by omega)];exact and_congr_right (fun _=>by omega))
    rw [(f.stock s).count s (by omega)] at m;omega
  · intro i l v o
    have m:T a Q i=min i (r-1):=by
      unfold T;rw [Gap.add _ (j:=2*a+min i (r-1)) (by omega) (by omega),
        popfull (r:=2*a+min i (r-1)) (fun z d u=>(C _ d (by omega)).mpr (by omega)),
        pop0 (l:=2*a+min i (r-1)) (fun z d u p=>by have := (C _ (by omega) (by omega)).mp p;omega)]
      omega
    exact ⟨by omega,by omega,(C _ (by omega) (by omega)).mpr (by omega),
      (C _ (by omega) (by omega)).mpr (by omega),by omega,.inl (by omega)⟩
  · unfold F;rw [popEq (Q:=P) (fun z l v=>by
      dsimp [Q];rw [duoEq];refine ⟨And.left,fun p=>⟨p,?_⟩⟩
      have := f.far _ l v p;unfold D;omega)]
    exact f.even
  rintro i l ⟨v,p⟩ j ⟨d,q⟩
  have := (C _ (by omega) (by omega)).mp p
  have := f.far _ (by omega) (by omega) q.1.1
  omega

end Flex
end
end NearPass.Index
