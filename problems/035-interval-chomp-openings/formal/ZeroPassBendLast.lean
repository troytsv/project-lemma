import ZeroPassBendLow
namespace Screen.DuoPass.FifthHigh.ZeroRead
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

namespace Bend

theorem last (s : Bounds a c k m) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q2 : P (3*a+2)) (mid : ∀ t, m<t → t≤k → P (3*a+t))
    (v : P (4*a+k+m)) (cap : ∀ t, P t → 4*a≤t → t=4*a+k+m)
    (d : hs a P%2=0) : ¬Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  let R:=cut a c P (4*a+k+m)
  have e : hs a R%2=0:=by unfold R;rw [extra (by omega)];exact d
  have ff : Room a c (3*a) R :=
    ⟨f.toReady.keep s.toSize (by omega),fun z l u=>⟨f.haveAt _ l u,by unfold D;omega⟩⟩
  have hm : R (3*a+(k+m)) := ⟨below s f v (by unfold D;omega) (by omega),by unfold D;omega⟩
  have z0 : R (3*a):=⟨q0,by unfold D;omega⟩
  have stop (z) (p:R z) : z<4*a:=by
    apply Nat.lt_of_not_ge;intro h;exact p.2 (.inl (cap z p.1 h).symm)
  have play (x) (p:R x) (l:3*a<x) (u:x<3*a+(k+m)) :
      Answer a c R x (3*a+(k+m)) := by
    let T:=duo a c R x (3*a+(k+m))
    have q : cut a c R x (3*a+(k+m)) :=⟨hm,by unfold D;omega⟩
    obtain ⟨j,b,w,g⟩ : ∃ j,m<j ∧ j≤k ∧ 3*a+j≠x :=
      ⟨if 3*a+k=x then k-1 else k,by split <;> omega⟩
    refine ⟨p,q,bareAny (P:=T) s (holdDuo s ff (by omega) (by omega))
      ⟨⟨z0,by unfold D;omega⟩,by unfold D;omega⟩
      (fun _ p=>Nat.le_of_lt (stop _ p.1.1)) (.inr ?_) ?_
      ⟨j,b,w,⟨⟨mid _ b w,by unfold D;omega⟩,by unfold D;omega⟩,by unfold D;omega⟩⟩
    · rw [Nat.add_assoc]
      exact iff_of_false (fun p=>Nat.lt_irrefl _ (stop _ p.1.1)) (fun p=>p.2 (.inl rfl))
    unfold T duo;unfold hs at e;rw [←toggle (by omega) (by omega) q c,←toggle (by omega) (by omega) p c];omega
  intro h
  apply (Interval.recursion.mp h).2
  refine ⟨4*a+k+m,v,Interval.recursion.mpr ⟨id,?_⟩⟩
  rintro ⟨x,p,g⟩
  change R x at p
  change Loss a c off (cut a c R x) at g
  by_cases b : x<3*a
  · have eq : cut a c R x=cut a c P x := by
      funext y;apply propext;unfold R cut
      exact ⟨fun v=>⟨v.1.1,v.2⟩,fun v=>⟨⟨v.1,fun t=>v.2 (by unfold D at *;omega)⟩,v.2⟩⟩
    exact (Interval.recursion.mp h).2 ⟨x,p.1,eq ▸ g⟩
  by_cases a0 : x=3*a
  · subst x
    have f' : Room a c (3*a+1) R :=⟨ff.toReady,fun z l u=>by
      by_cases v:z=3*a
      · exact v ▸ z0
      exact ff.haveAt _ l (by omega)⟩
    exact (CoastPass.zero s.toSize s.e f' (by omega)).reject ⟨p,g⟩
  have :=stop x p
  by_cases d : x=3*a+(k+m)
  · subst x
    exact ((play (3*a+2) ⟨q2,by unfold D;omega⟩ (by omega) (by omega)).flip
      (by unfold D;omega)).reject ⟨p,g⟩
  exact (play _ p (by omega) (by omega)).reject ⟨p,g⟩

#print axioms last
end Bend

end
end Screen.DuoPass.FifthHigh.ZeroRead
