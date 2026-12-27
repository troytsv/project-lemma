import EdgeFifthTrackBank
namespace Screen.DuoPass.EdgeFifth.Solo
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Current.Wide.Arch.CoastPass
noncomputable section
variable {a c k m i j u v l b x y : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def links (a m : Nat) (P : Board) :=
  ∀ j, 3≤j → j<m-2 → j%2=1 → (P (3*a+j) ↔ P (3*a+(j+1)))

theorem Track.board {t : Track} {d : Nat} (acc : t.accept d=true) (s : Bounds a c k m)
    (f : Ready a c P) (cap : ∀ y, P y → y≤4*a)
    (drow : ∀ z, z<k+m → P (2*a+z)) (q0 : P (3*a))
    (a0 : ink P (4*a)=t.top)
    (few : pop (CrestPass.hole a P) (m+1) (k+1)≤1)
    (high : ∀ i, (i,pop (CrestPass.hole a P) (m+1) (k+1)) ∈ rim →
      (joint a k P m,joint a k P (m-1),i) ∈ t.start)
    (low : (joint a k P 2,joint a k P 1) ∈ t.finish)
    (eq : t.countIt=true → mass a k P (m-2)%2=d%2)
    (ps : t.linked=true → links a m P) : Loss a c off P ↔ t.target=1 := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd
  obtain ⟨r,eqr⟩:∃ r, m+(1+2*r)=k := ⟨(k-m)/2,by omega⟩
  obtain ⟨b,len⟩:∃ b, 3+2*b+3=m := ⟨(m-6)/2,by omega⟩
  have z : (outside m (Profile.slot a P) r 3,pop (CrestPass.hole a P) (m+1) (k+1)) ∈ rim := by
    rw [←eqr] at few
    rw [←eqr,←Nat.zero_add (pop _ _ _)]
    refine runOut r (.head _) (by omega) ?_ (by omega)
    intro j l u
    unfold Profile.slot
    rw [onB.mpr (drow _ (by omega))]
    cases ink P (3*a+j) <;> decide
  rw [←lowerBoard s.toSize (CrestWord.certify eqr len) f cap,CrestRead.calculate,Profile.tip,
    onB.mpr (show P (2*a) from drow 0 (by omega)),onB.mpr q0,a0]
  refine iff_of_eq (congrArg (fun v=>v=1) (Track.visit acc (a:=a) (k:=k) (P:=P)
    (joint a k P) b len (high _ z) low eq ?_ ?_))
  · intro j l u
    refine ⟨?_,rfl⟩
    unfold joint
    rw [Nat.add_assoc (2*a) k,onB.mpr (drow _ (by omega)),onB.mpr (drow _ (by omega))]
    cases ink P (3*a+j) <;> cases ink P (3*a+k+j) <;> decide
  intro h j l u q
  apply Bool.eq_iff_iff.mpr
  simp only [joint,onB]
  exact ps h j l u q

theorem massEq (m : Nat)
    (eq : ∀ z, (3*a+3≤z ∧ z≤3*a+(m-2)) ∨ (3*a+k+3≤z ∧ z≤3*a+k+(m-2)) →
       (P z ↔ Q z)) : mass a k P (m-2)=mass a k Q (m-2) :=
  by
    unfold mass
    rw [popEq (Q:=Q) (fun z l u=>eq z (.inl (by omega))),popEq (P:=P) (Q:=Q) (fun z l u=>eq z (.inr (by omega)))]

theorem massLoss (s : Bounds a c k m) (pt : P x)
    (q : (3*a+3≤x ∧ x≤3*a+(m-2)) ∨ (3*a+k+3≤x ∧ x≤3*a+k+(m-2)))
    (eq : ∀ z, (3*a+3≤z ∧ z≤3*a+(m-2)) ∨ (3*a+k+3≤z ∧ z≤3*a+k+(m-2)) →
      (Q z ↔ P z ∧ z≠x)) : mass a k Q (m-2)+1=mass a k P (m-2) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  unfold mass
  rcases q with q|q
  · have d:=popDrop (Q:=Q) (l:=3*a+3) (r:=3*a+(m-2)+1) (by omega) (by omega)
      pt (fun z l u=>eq _ (.inl (by omega)))
    rw [popEq (Q:=P) (l:=3*a+k+3)];omega
    intro z l u;rw [eq _ (.inr (by omega)),and_iff_left (by omega)]
  have d:=popDrop (Q:=Q) (l:=3*a+k+3) (r:=3*a+k+(m-2)+1) (by omega) (by omega)
    pt (fun z l u=>eq _ (.inr (by omega)))
  rw [popEq (Q:=P) (l:=3*a+3)];omega
  intro z l u;rw [eq _ (.inl (by omega)),and_iff_left (by omega)]

#print axioms Track.board
end
end Screen.DuoPass.EdgeFifth.Solo
