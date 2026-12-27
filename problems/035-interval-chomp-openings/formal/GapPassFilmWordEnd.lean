import GapPassFilmWord
namespace Screen.DuoPass.Film
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow Screen.DuoPass.FifthHigh
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 5000
namespace Override


theorem word (s : Bounds a c k n) (f : Room a c (3*a) P)
    (l : 3≤i) (r':i<j) (v : j≤b) (w : b≤j+1) (e : b%2=0) (u : b≤n-2)
    (q : ∀ t,t≤a → (P (3*a+t) ↔ t≠1 ∧ t≠2 ∧ t≠i ∧ t≠j ∧ t≠k+b ∧ t≠k+n))
    (cap : ∀ t,P t → t≤4*a) : Loss a c off P := by
  have :=s.sum;have :=s.l;have :=s.w;have :=s.offset;have :=s.e
  have empty : pop (CrestPass.hole a P) (n+1) (k+1)=0 :=
    pop0 (fun x l u g=>g ((q _ (by omega)).mpr (by omega)))
  apply readBoard s.toSize s.e (by omega) f ((q 0 (by omega)).mpr (by omega)) cap (by omega)
  intro r t h p _
  rw [empty] at p
  simp [CrestPass.rim] at p;subst t
  have o : P (4*a):=by rw [show 4*a=3*a+a by omega,q _ (by omega)];omega
  have letter (x) (lx : 1≤x) (ux : x≤n) : joint a k P x =
      ⟨decide (x≠1 ∧ x≠2 ∧ x≠i ∧ x≠j),true,decide (x≠b ∧ x≠n),true⟩ := by
    simp only [joint,Joint.mk.injEq,Nat.add_assoc (3*a) k]
    refine ⟨Bool.eq_iff_iff.mpr ?_,onB.mpr (f.haveAt _ (by omega) (by omega)),
      Bool.eq_iff_iff.mpr ?_,onB.mpr (f.haveAt _ (by omega) (by omega))⟩
    · rw [onB,q _ (by omega),decide_eq_true_eq];omega
    rw [onB,q _ (by omega),decide_eq_true_eq];omega
  have inside (x) (lx : 1≤x) (ux : x<n) : joint a k P x=sign i j b x := by
    rw [letter _ lx (by omega)]
    unfold sign
    repeat' first | split | omega |
      rw [decide_eq_true (by omega : x≠1 ∧ x≠2 ∧ x≠i ∧ x≠j)] |
      rw [decide_eq_false (by omega : ¬(x≠1 ∧ x≠2 ∧ x≠i ∧ x≠j))] |
      rw [decide_eq_true (by omega : x≠b ∧ x≠n)] |
      rw [decide_eq_false (by omega : ¬(x≠b ∧ x≠n))] | rfl
  have top : joint a k P (3+2*r+3)=Profile.first := by
    rw [h,letter _ (by omega) (by omega),decide_eq_true (by omega : n≠1 ∧ n≠2 ∧ n≠i ∧ n≠j),
      decide_eq_false (by omega : ¬(n≠b ∧ n≠n))];rfl
  have side : joint a k P (3+2*r+2)=solid := by
    rw [inside _ (by omega) (by omega)];unfold sign;repeat' first | split | omega | rfl
  rw [onB.mpr o,header,top,side,inside _ (by omega) (by omega),start l r' v w e (by omega)]
  exact read l r' v w e r (fun t l u=>inside t l (by omega))

#print axioms word

end Override
end
end Screen.DuoPass.Film
