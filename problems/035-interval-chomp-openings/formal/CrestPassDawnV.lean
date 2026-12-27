import CrestPassDawnShift
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Screen.Coast.Narrow
set_option maxRecDepth 5000
namespace Dawn


theorem readV (n : Nat)
    (f : ∀ j, 4≤j → j≤3+2*n → joint a k P j=solid)
    (p : joint a k P 1=behindH) (q : joint a k P 2=solid)
    (z : joint a k P 3=behindH) :
    CrestRead.inside (joint a k P) right n 216 = 0 := by
  induction n with
  | zero => rw [CrestRead.inside,p,q,z];decide +kernel
  | succ n ih =>
    rw [CrestRead.inside,f _ (by omega) (by omega),f _ (by omega) (by omega),
      show stride solid solid 216=216 by decide +kernel]
    exact ih (fun j l u=>f _ l (by omega))

theorem guardV (s : Bounds a c k m) (f : Room a c (3*a) P)
    (zero : P (3*a)) (cap : ∀ x, P x → x<4*a)
    (l : m<i) (u : i≤k) (q : ∀ j, 1≤j → j<a → (P (3*a+j) ↔ j≠1 ∧ j≠3 ∧ j≠i)) :
    ¬ Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have v : pop (hole a P) (m+1) (k+1)=1 := by
    refine popSingle (by omega : m+1≤i) (by omega) (by rw [CrestPass.hole,q _ (by omega) (by omega)];omega) ?_
    intro j l u p;rw [CrestPass.hole,q _ (by omega) (by omega)] at p;omega
  refine readFail s.toSize s.e (by omega) f zero (fun _ p=>Nat.le_of_lt (cap _ p)) (by omega) ?_
  intro n r b d _
  have j (x) (l : 1≤x) (u : x≤m) : joint a k P x=⟨ink P (3*a+x),true,true,true⟩ := by
    rw [joint,onB.mpr (f.haveAt (2*a+x) (by omega) (by omega)),
      onB.mpr (f.haveAt (2*a+k+x) (by omega) (by omega)),Nat.add_assoc,
      onB.mpr ((q (k+x) (by omega) (by omega)).mpr (by omega))]
  have y (x) (g : 4≤x ∨ x=2) (u : x≤m) : joint a k P x=solid := by
    rw [j _ (by omega) u,onB.mpr ((q x (by omega) (by omega)).mpr (by omega))];rfl
  have z (x) (g : x=1 ∨ x=3) : joint a k P x=behindH := by
    rw [j _ (by omega) (by omega),offB.mpr (show ¬P (3*a+x) by
      rw [q _ (by omega) (by omega)];omega)];rfl
  rw [v] at d
  simp [rim] at d
  rw [offB.mpr (show ¬P (4*a) from fun p=>Nat.lt_irrefl _ (cap _ p)),header,
    y _ (by omega) (by omega),y _ (by omega) (by omega),y _ (by omega) (by omega),
    show openAt solid solid solid r=216 by rcases d with rfl|rfl <;> decide +kernel]
  exact readV n (fun j l u=>y _ (by omega) (by omega)) (z _ (by omega)) (y _ (by omega) (by omega)) (z _ (by omega))

#print axioms guardV
end Dawn

end
end Screen.DuoPass.FifthHigh
