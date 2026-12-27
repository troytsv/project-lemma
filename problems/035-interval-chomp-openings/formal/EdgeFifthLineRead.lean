import EdgeFifthTrackBoard
namespace Screen.DuoPass.EdgeFifth.Solo
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Current.Wide.Arch.CoastPass
noncomputable section
variable {a c k m i j u v l b x y : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

abbrev voidV (k m i j : Nat) := m<i ∧ i≤k ∨ j=m+1
abbrev Hidden (m j : Nat) := j=1 ∨ (3≤j ∧ j≤m-2) ∨ j=m+1
abbrev Intact (m k b : Nat) := k+m≤b

theorem Line.read {t : Track} {d : Nat} (acc : t.accept d=true)
    (s : Bounds a c k m) (p : Line a c k m u P)
    (l : 1≤i) (_h : i≤k+m-2) (jv : Hidden m j) (only : j=m+1 → i≤2)
    (f : Ready a c Q) (cap : ∀ y, Q y → y≤4*a) (a0 : ink Q (4*a)=t.top)
    (b0 : Intact m k b) (drow : ∀ z, z<a → (Q (2*a+z) ↔ z≠b))
    (qrow : ∀ z, z<a → (Q (3*a+z) ↔ P (3*a+z) ∧ z≠i ∧ z≠j))
    (high : ∀ r, ((voidV k m i j ∧ (r=15 ∨ r=16)) ∨ (¬voidV k m i j ∧ r=7)) →
      (⟨decide (m≠i),true,false,decide (k+m≠b)⟩,
       ⟨decide (m-1≠i),true,false,true⟩,r) ∈ t.start)
    (low : (⟨decide (2≠i),true,decide (k+2≠i),true⟩,
          ⟨false,true,decide (k+1≠i),true⟩) ∈ t.finish)
    (eq : t.countIt=true → mass a k Q (m-2)%2=d%2)
    (ps : t.linked=true → links a m Q) : Loss a c off Q ↔ t.target=1 := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=p.low;have :=p.high
  unfold Intact at b0
  unfold Hidden at jv
  have mid (z) (l : m+1≤z) (h : z<k+1) : CrestPass.hole a Q z ↔ z=i ∨ z=j := by
    rw [CrestPass.hole,qrow _ (by omega),and_iff_right (p.center _ (by omega) (by omega))]
    omega
  have slots : (voidV k m i j ∧ pop (CrestPass.hole a Q) (m+1) (k+1)=1) ∨
      (¬voidV k m i j ∧ pop (CrestPass.hole a Q) (m+1) (k+1)=0) := by
    by_cases d : voidV k m i j
    · left;refine ⟨d,?_⟩
      rcases d with d|d
      · exact popSingle (x:=i) (by omega) (by omega)
          ((mid i (by omega) (by omega)).mpr (.inl rfl))
          (fun z l u r=>by have :=(mid z l u).mp r;omega)
      exact popSingle (x:=j) (by omega) (by omega)
        ((mid j (by omega) (by omega)).mpr (.inr rfl))
        (fun z l u r=>by have :=(mid z l u).mp r;omega)
    refine .inr ⟨d,pop0 ?_⟩
    intro z l h r;have :=(mid z l h).mp r
    unfold voidV at d;omega
  have read (z) (l : 1≤z) (v : z≤m) :
      joint a k Q z=⟨ink P (3*a+z) && decide (z≠i ∧ z≠j),true,
       ink P (3*a+(k+z)) && decide (k+z≠i ∧ k+z≠j),decide (k+z≠b)⟩ := by
    simp only [joint,Joint.mk.injEq,onB]
    rw [Nat.add_assoc (3*a) k,Nat.add_assoc (2*a) k]
    refine ⟨Bool.eq_iff_iff.mpr ?_,(drow _ (by omega)).mpr (by omega),
      Bool.eq_iff_iff.mpr ?_,Bool.eq_iff_iff.mpr ?_⟩
    all_goals simp only [onB,Bool.and_eq_true,decide_eq_true_eq]
    all_goals first | rw [qrow _ (by omega)] | rw [drow _ (by omega)]
  have drop (z) (d : z≠j) : decide (z≠i ∧ z≠j)=decide (z≠i) := by simp [d]
  refine Track.board acc s f cap (fun z v=>(drow _ (by omega)).mpr (by omega))
    ((qrow 0 (by omega)).mpr ⟨p.q0,by omega⟩) a0 (by omega) ?_ ?_ eq ps
  · intro r w
    rw [read m (by omega) (by omega),read (m-1) (by omega) (by omega),
      onB.mpr (p.center m (by omega) (by omega)),onB.mpr (p.center (m-1) (by omega) (by omega)),
      offB.mpr (p.gap _ (by omega) (by omega)),offB.mpr (p.gap _ (by omega) (by omega))]
    simp only [drop m (by omega),drop (m-1) (by omega),Bool.true_and,Bool.false_and,
      decide_eq_true (show k+(m-1)≠b by omega)]
    apply high
    simp [rim] at w
    rcases slots with g|g
    · exact .inl ⟨g.1,by omega⟩
    exact .inr ⟨g.1,by omega⟩
  rw [read 2 (by omega) (by omega),read 1 (by omega) (by omega),
    onB.mpr p.q2,offB.mpr p.q1,onB.mpr (p.center _ (by omega) (by omega)),
    onB.mpr (p.center _ (by omega) (by omega))]
  simp only [drop 2 (by omega),drop (k+1) (by omega),drop (k+2) (by omega),
    Bool.true_and,Bool.false_and,decide_eq_true (show k+1≠b by omega),
    decide_eq_true (show k+2≠b by omega)]
  exact low
#print axioms Line.read
end
end Screen.DuoPass.EdgeFifth.Solo
