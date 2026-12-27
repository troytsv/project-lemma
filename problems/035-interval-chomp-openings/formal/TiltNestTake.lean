import TiltNestPane
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace Croft
open UpperShelf
open Screen.Coast
variable {a c k m n r i j h g l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 4200000



theorem Garden.finish (s : Bounds a c k m) (u : Garden a c k m b g h t P)
    (d : Mode) (f : Ready a c Q) (cap : ∀ z,Q z→z<4*a)
    (de : ∀ z,z<a→(Q (2*a+z) ↔ P (2*a+z)))
    (l : 1≤i) (r : i<h) (y : d=.high → 4≤i)
    (low : d=.low → P (3*a+i))
    (high : d=.high → P (3*a+(k+i)))
    (eq : ∀ z,z<a→(Q (3*a+z) ↔ P (3*a+z) ∧
      (d≠.low ∨ z≠i ∧ z≠h) ∧ (d≠.high ∨ z≠k+i ∧ z≠m+1))) :
    Loss a c off Q := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=u.l;have :=u.ge;have :=u.le;have :=u.top;have :=u.hE;have :=u.tE;have :=u.gO
  have hz (j) (v : 1≤j) (w : j≤m) :
      Q (3*a+k+j) ↔ P (3*a+k+j) ∧ (d≠.high ∨ j≠i) := by
    rw [Nat.add_assoc,eq _ (by omega)];apply and_congr_right;intro;rw [and_iff_right (Or.inr (by omega)),and_iff_left (by omega)];simp only [ne_eq,Nat.add_right_inj]
  have z : hi a k P (h-1)=0 := by
    apply pop0;intro j l r p;apply p
    rw [show 3*a+j=3*a+k+(j-k) by omega];exact (u.hh _ (by omega) (by omega)).mpr (by omega)
  refine Pane.loss (h:=h) (t:=t) (d:=d) s
    ⟨f,cap,fun z l=>(de z l).trans (u.d _ l),?_,fun q=>u.noQ s ((eq _ (by omega)).mp q).1,?_,
      ?_,?_,?_,?_,?_,?_⟩ (by omega) u.le u.top u.hE u.tE
  · exact (eq 0 (by omega)).mpr ⟨u.zeroQ,.inr (by omega),.inr (by omega)⟩
  · intro z w b
    rw [eq _ (by omega),and_iff_right (u.highQ _ (by omega) b)]
    by_cases lo:d=.low <;> by_cases hi:d=.high <;> simp [lo,hi] <;> omega
  · rw [hz _ (by omega) (by omega),u.hh _ (by omega) (by omega)];omega
  · intro j l b;rw [hz _ l (by omega),u.hh _ l (by omega)]
    exact ⟨by omega,by by_cases q:d=.high;exact .inr (by have:=y q;omega);exact .inl q⟩
  · intro j l b p;exact u.dark _ l b ((hz _ (by omega) b).mp p).1
  · intro j l b e
    rw [hz _ (by omega) (by omega),hz _ (by omega) (by omega),u.pair _ l b e,
      and_iff_left (Or.inr (by omega)),and_iff_left (Or.inr (by omega))]
  · have w :=u.weight (h-1) (by omega) (by omega)
    by_cases q:d=.low
    · have m : lo a P (h-1)+1=lo a Q (h-1) := by
        apply holeGain l (by omega) (low q)
        intro j l v;rw [eq _ (by omega)];apply and_congr_right;intro;rw [q];simp;omega
      rw [q,Mode.lowN,←m];omega
    have m : lo a Q (h-1)=lo a P (h-1) := by
      apply holeEq;intro j l v;rw [eq _ (by omega)];apply and_iff_left
      exact ⟨.inl q,.inr (by omega)⟩
    rw [m,w];cases d <;> first | rfl | contradiction
  by_cases q:d=.high
  · have m : hi a k P (h-1)+1=hi a k Q (h-1) := by
      apply holeGain (by omega) (by omega) (high q)
      intro j l v;rw [eq _ (by omega)];apply and_congr_right;intro;rw [q];simp;omega
    rw [q,Mode.highN,←m,z] <;> rfl
  have m : hi a k Q (h-1)=hi a k P (h-1) := by
    apply holeEq;intro j l v;rw [eq _ (by omega)];apply and_iff_left
    exact ⟨.inr (by omega),.inl q⟩
  rw [m,z];cases d <;> first | rfl | contradiction
#print axioms Garden.finish

end Croft
end
end Screen.DuoPass.FifthHigh

