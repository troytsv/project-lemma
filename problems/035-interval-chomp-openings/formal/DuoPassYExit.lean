import DuoPassYRun
namespace Screen.DuoPass.Y
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000


def aim (a k m i : Nat) := 3*a+(if i%2=0 then m+1 else k+i+1)

theorem exit (sz : Size a c k m) (e : m%2=0) (w : 3*m≤k+1) (h : 10≤m)
    (p : Core a c m i P) (u : i≤m-2) (ex : x=4*a ∨ x=3*a+k+m) :
    Loss a c off (duo a c P x (aim a k m i)) := by
  have := sz.sum; have := sz.offset; have := sz.big; have := p.low
  have upper : i%2=1 → i≤m-3 := by omega
  let R := duo a c P x (aim a k m i)
  have f : Room a c (3*a) R := kept sz p.f (by omega) (by unfold aim; omega)
  have q (j) (v : j<a) : R (3*a+j) ↔ j≠1 ∧ j≠i ∧
      (i%2=0 → j≠m+1) ∧ (i%2=1 → j≠k+i+1) ∧ (j=k+m → x=4*a) := by
    unfold R duo cut D aim
    rw [p.q _ v]
    split <;> omega
  have top : R (4*a) ↔ x=3*a+k+m := by
    unfold R duo cut D aim
    simp only [p.top,true_and]; split <;> omega
  have q0 := (q 0 (by omega)).mpr (by omega)
  have count : pop (CrestPass.hole a R) (m+1) (k+1) = if i%2=0 then 1 else 0 := by
    split
    · have f : CrestPass.hole a R (m+1) := by unfold CrestPass.hole; rw [q _ (by omega)]; omega
      apply popSingle (by omega) (by omega) f
      intro z l r v; unfold CrestPass.hole at v; rw [q _ (by omega)] at v; omega
    apply pop0
    intro z l r v; unfold CrestPass.hole at v; rw [q _ (by omega)] at v; omega
  refine readBoard sz e (by omega) f q0 (fun _ d => p.stop _ d.1.1)
    (by rw [count]; split <;> omega) ?_
  intro n s eq r _
  rw [count] at r
  have ss : ∃ t, (t=15 ∨ t=16) ∧ s=(if i%2=0 then t else 7) := by
    split at r <;> simp [rim] at r
    · exact ⟨s,by omega,by rw [ite_eq_left (by assumption)]⟩
    exact ⟨16,.inr rfl,by rw [ite_eq_right (by assumption)]; omega⟩
  obtain ⟨t,d,rfl⟩ := ss
  let z := ink R (3*a+k+m)
  have head : joint a k R m=⟨true,true,z,true⟩ := by
    unfold joint
    rw [onB.mpr ((q _ (by omega)).mpr (by omega)),
        onB.mpr (f.haveAt (2*a+m) (by omega) (by omega)),
        onB.mpr (f.haveAt (2*a+k+m) (by omega) (by omega))]
  have tip : ink R (4*a)=(!z) := by
    unfold z
    rw [Nat.add_assoc (3*a)]
    by_cases g : x=4*a
    · rw [offB.mpr (mt top.mp (by omega)), onB.mpr ((q _ (by omega)).mpr (by omega))]
      rfl
    rw [onB.mpr (top.mpr (by omega)),offB.mpr (mt (q _ (by omega)).mp (by omega))]
    rfl
  have mid (j) (l : 1≤j) (v : j<m) : joint a k R j = glyph i j := by
    unfold joint glyph
    rw [onB.mpr (f.haveAt (2*a+j) (by omega) (by omega)),
        onB.mpr (f.haveAt (2*a+k+j) (by omega) (by omega)),Nat.add_assoc (3*a)]
    split
    · rw [offB.mpr (mt (q _ (by omega)).mp (by omega)),onB.mpr ((q _ (by omega)).mpr (by omega))]
      rfl
    rw [onB.mpr ((q _ (by omega)).mpr (by omega))]
    split
    · rw [offB.mpr (mt (q _ (by omega)).mp (by omega))]; rfl
    rw [onB.mpr ((q _ (by omega)).mpr (by omega))]; rfl
  have l : glyph i (m-1)=solid := by unfold glyph; split; omega; split; omega; rfl
  rw [CrestRead.header,eq,show 3+2*n+2=m-1 by omega,show 3+2*n+1=m-2 by omega,
    head,mid _ (by omega) (by omega),mid _ (by omega) (by omega),l,
    headerStep z t d h p.low u e,tip,show m-3=3+2*n by omega]
  exact read z h p.low n (by omega) (fun _ l v => mid _ l (by omega))

#print axioms exit

end
end Screen.DuoPass.Y

