import CrestPassMidPlay
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000
open FifthHigh Narrow.Shore

theorem budget (s:Bounds a c k m)
    (band:∀ z,4*a+m+1≤z → z<4*a+k-2 → z≠x → P z) :
    little a m P+2≤spare a k m P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have bound:=Narrow.sumPop P (4*a+3) (4*a+m+1)
  have up:=Narrow.sumPop P (4*a+m+1) (4*a+k-2)
  have cnt:=maxTwo (P:=fun z=>¬P z) (l:=4*a+m+1) (r:=4*a+k-2) (i:=x) (j:=x) (by
    intro z l u p;by_cases b:z=x
    · exact .inl b
    exact False.elim (p (band _ l u b)))
  unfold little spare;omega

theorem plain (s:Bounds a c k m) (h:Skin a c k m P) (cap:∀ z,P z → z≤5*a+1)
    (no:¬P (5*a)) (odd:pop P (4*a+3) (5*a)%2=1)
    (band:∀ z,4*a+m+1≤z → z<5*a → (P z ↔ z≠x))
    (awake:¬goodAt a c off P (4*a-1)) : Solid a c k m P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have e:=budget s (P:=P) (x:=x) (fun z l u d=>(band _ l (by omega)).mpr d)
  have top : late a k P%2=1 ↔ x<4*a+k+4 ∨ 5*a≤x := by
    unfold late
    by_cases q : 4*a+k+4≤x ∧ x<5*a
    · have n:=popDrop (P:=fun _=>True) (Q:=P) q.1 q.2 trivial (by
        intro z l u;rw [band _ (by omega) u,true_and])
      rw [popfull (P:=fun _=>True) (by intros;trivial)] at n;omega
    rw [popfull (by intro z l u;exact (band _ (by omega) u).mpr (by omega))];omega
  refine ⟨⟨h,no,cap,odd,by omega⟩,?_,awake,?_⟩
  · unfold Aperture;rw [top,band _ (by omega) (by omega)];omega
  intro z l u p bad
  right
  have t:=Deck.flagOff s l (by omega) p (by
    unfold Aperture;rw [top,band _ (by omega) (by omega)];omega) bad
  have :=top.mp t.2.1
  exact ⟨(band _ (by omega) (by omega)).mpr (by omega),fun _=>e⟩

theorem screenLast (s:Bounds a c k m) (h:Land a c k m P)
    (v:∀ z,4*a+k+2≤z → z<5*a-1 → P z) : ¬goodAt a c off P (4*a-1) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  exact (h.highH s (by rw [popfull v];omega)).reject

theorem finalDesk (s:Bounds a c k m) (h:Final.Lane a c m P) (l:4*a+m≤x) (u:x<5*a) :
    Skin a c k m (duo a c P x (5*a)) ∧
    (¬goodAt a c off (duo a c P x (5*a)) (4*a-1) → Solid a c k m (duo a c P x (5*a))) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=s.odd
  let R:=duo a c P x (5*a)
  have cap(z) (q:R z) : z≤5*a+1:=by
    have :=h.top z q.1.1;have g:=q.1.2;unfold D at g;omega
  have f:Room a c (4*a+1) R:=⟨(h.f.toReady.keep s.toSize (by omega)).keep s.toSize (by omega),
    fun z l u=>⟨⟨h.f.haveAt _ l u,by unfold D;omega⟩,by unfold D;omega⟩⟩
  have sk:Skin a c k m R:=⟨⟨f,fun z p l=>by have :=cap z p;omega⟩,
    ⟨⟨h.x,by unfold D;omega⟩,by unfold D;omega⟩,fun q=>h.two q.1.1,
    ⟨⟨h.full _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩⟩
  have eq(z) (v:4*a+3≤z) (b:z<5*a):R z ↔ P z ∧ z≠x:=by
    unfold R duo cut;rw [and_assoc];apply and_congr_right;intro _;unfold D;omega
  have count:=popDrop (P:=P) (Q:=R) (by omega:4*a+3≤x) u (h.full _ l (by omega)) eq
  rw [Rim.popAdd P (j:=4*a+m) (by omega) (by omega),
     popfull (l:=4*a+m) (by intro z l u;exact h.full _ l (by omega))] at count
  have :=h.e
  unfold R at count
  exact ⟨sk,plain s sk cap (fun q=>q.2 (.inl rfl)) (by omega)
     (x:=x) (fun z l u=>(eq z (by omega) u).trans (and_iff_right (h.full _ (by omega) (by omega))))⟩

#print axioms plain
#print axioms finalDesk

end
end Screen.DuoPass.Middle
