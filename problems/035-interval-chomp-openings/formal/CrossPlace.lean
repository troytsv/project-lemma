import CrossStop
namespace Screen.Coast.Cross.Shelf
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

open Strand

structure Panel (a c k n : Nat) (P:Board) : Prop extends Base a c k n P where
  q:P (3*a+1)
  d:Narrow.even a P
  cap:∀ z,P z → z≤4*a+n+1
  xp:twinned (n-2) (4*a) P
  no:¬P (4*a+n)
  ep:P (4*a+(n-1)) ↔ P (4*a+(n+1))
  tipQ:P (4*a+(n+1)) → P (3*a+(n-1))

theorem Panel.upper (s:Bounds a c k n) (h:Panel a c k n P) :
    pop P (4*a+1) (4*a+n+2)%2=0 := by
  have :=s.l;have :=s.e
  have e:pop P (4*a+1) (4*a+(n-1))%2=0:=by
    rw [show 4*a+(n-1)=4*a+1+2*((n-2)/2) by omega]
    apply DuoPass.Y.pairedCount
    intro j l
    rw [show 4*a+1+2*j+1=4*a+((1+2*j)+1) by omega,Nat.add_assoc]
    exact h.xp _ (by omega) (by omega) (by omega)
  have w : bit P (4*a+(n-1))=bit P (4*a+n+1) := by
    unfold bit;rw [Nat.add_assoc, propext h.ep]
  rw [grow _ (by omega),grow _ (by omega),bit0 h.no,show 4*a+n=4*a+(n-1)+1 by omega,grow _ (by omega), w,show 4*a+(n-1)+1=4*a+n by omega]
  omega

theorem Panel.place (s:Bounds a c k n) (h:Panel a c k n P)
    (x) (l:3*a+(n-1)≤x ∧ (3*a+(n+1)<x ∨ ¬P (4*a+(n+1)))) (u:x≤4*a) (px:P x) :
    ¬Loss a c off (cut a c P x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  obtain ⟨y,b,g,py,w⟩ : ∃ y,3*a+(n+1)<y ∧ y≤4*a ∧ P y ∧ x≠y ∧ (y=3*a+(n+3) ∨ 3*a+k<y) ∧
      (¬(duo a c P x y) (4*a)) ∧ ¬(duo a c P x y) (3*a+k+n) := by
    by_cases t : x≤3*a+k+n-1
    · by_cases v:P (4*a)
      · refine ⟨4*a,by omega,by omega,v,by omega,.inr (by omega),fun p=>p.2 (.inl rfl),?_⟩
        rw [Nat.add_assoc];exact fun d=>h.tip.mp v d.1.1
      have u := Classical.byContradiction (mt h.tip.mpr v)
      rw [← Nat.add_assoc] at u
      exact ⟨3*a+k+n,by omega,by omega,u,by omega,.inr (by omega),fun p=>v p.1.1,fun p=>p.2 (.inl rfl)⟩
    have v :=h.tip
    rw [←Nat.add_assoc] at v
    refine ⟨3*a+(n+3),by omega,by omega,(h.mid _ (by omega) (by omega)).mpr (by omega),by omega,.inl rfl,?_,?_⟩
    · intro p
      have t':=v.mp p.1.1
      by_cases e:x=4*a
      · exact p.1.2 (.inl (by omega))
      exact t' (by rwa [←show x=3*a+k+n by omega])
    intro p
    by_cases d:x=4*a
    · rw [d] at px;exact v.mp px p.1.1
    exact p.1.2 (.inl (by omega))
  let R:=duo a c P x y
  have eq (z) (a':z≤4*a+n+1) (pz:P z) : R z ↔ P z ∧ z≠x ∧ z≠y := by
    simp only [R,duo,cut,D,and_assoc]
    refine and_congr_right fun _=>?_
    have r : z≤4*a+(n-2) ∨ 3*a+(n+1)<x :=by
      by_cases e:3*a+(n+1)<x
      · omega
      have nn:=l.2.resolve_left e
      have nb:=mt h.ep.mp nn
      have zn:=h.no
      by_cases u:z≤4*a+(n-2)
      · omega
      rcases show z=4*a+(n-1) ∨ z=4*a+n ∨ z=4*a+(n+1) by omega with rfl|rfl|rfl
      · contradiction
      · contradiction
      · contradiction
    omega
  intro no
  apply (recursion.mp no).2
  refine ⟨y,⟨py,by unfold D;omega⟩,wideMatch (P:=R) s
    (CrestPass.kept s.toSize h.f (by omega) (by omega))
    ((eq _ (by omega) h.q0).mpr ⟨h.q0,by omega,by omega⟩) ((eq _ (by omega) h.q).mpr ⟨h.q,by omega,by omega⟩)
    (iff_of_false w.2.2.1 w.2.2.2) (fun z p=>by have :=h.cap z p.1.1;omega) ?_
    (Narrow.two (by omega) (by omega) (by omega) g px py w.1 h.d c) ?_⟩
  · rw [popEq (Q:=P)]
    · exact h.upper s
    intro z l u
    exact ⟨fun v=>v.1.1,fun v=>(eq z (by omega) v).mpr ⟨v,by omega,by omega⟩⟩
  intro t
  have wy:=w.2.1
  obtain ⟨j,v,r,u₀,no⟩ : ∃ j, k-2≤j ∧ j≤k ∧ 3*a+j≠t ∧ 3*a+j≠x := by
    by_cases d : 3*a+k≠t ∧ 3*a+k≠x
    · exact ⟨k,by omega,by omega,d⟩
    by_cases d : 3*a+(k-1)≠t ∧ 3*a+(k-1)≠x
    · exact ⟨k-1,by omega,by omega,d⟩
    exact ⟨k-2,by omega,by omega,by omega,by omega⟩
  have v₀:=(h.mid j (by omega) (by omega)).mpr (by omega)
  exact ⟨j,by omega,r,u₀,(eq _ (by omega) v₀).mpr ⟨v₀,no,by omega⟩⟩

#print axioms Panel.place
end
end Screen.Coast.Cross.Shelf
