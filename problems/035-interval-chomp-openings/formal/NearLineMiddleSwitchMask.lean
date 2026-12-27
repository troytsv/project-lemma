import NearLineMiddleSwitchAct
namespace NearPass.Switch
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing
open Anchor.Spine
open Fold

theorem mask (n : 2≤t) (ev : t%2=0) (p : 1≤q) (o : q%2=1)
    (d : q≤l) (b : l<r) (guard : r<t → r%2=1 → l%2=0 ∧ l+1<r)
    (u : ∀ z,3*a≤z → z<3*a+t → (P z ↔ 3*a+q≤z ∧ z≠3*a+l ∧ z≠3*a+r)) :
    Returns a t P := by
  have start : ∀ j,j≤l → j≤t → j%2=1 → Trace P (3*a) (3*a+j) 1 := by
    intro j h k e
    by_cases f : j≤q
    · apply Trace.empty.fill (by omega)
      intro z y w;rw [u _ y (by omega)];omega
    have x : Trace P (3*a) (3*a+q) 1 := by
      apply Trace.empty.fill (by omega)
      intro z y w;rw [u _ y (by omega)];omega
    apply x.extend (by omega) (by omega) (by omega) _ (by omega)
    intro z y w i
    rw [u _ (by omega) (by omega),u _ (by omega) (by omega)];omega
  by_cases hi : t-1≤l
  · exact .left ((start (t-1) hi (by omega) (by omega)).weaken (by omega))
  by_cases parity : l%2=0
  · have j := start (l-1) (by omega) (by omega) (by omega)
    have k : P (3*a+(l-1)) := (u _ (by omega) (by omega)).mpr (by omega)
    have z : ¬ P (3*a+l) := by rw [u _ (by omega) (by omega)];omega
    by_cases f : t=l+2
    · have ne : r≠l+1 := by intro r;have :=guard (by omega) (by omega);omega
      refine .right (u:=l-1) (.inr (by omega)) (j.weaken (by omega)) k ?_ ?_
      · rw [u _ (by omega) (by omega)];omega
      intro y v w;rw [show y=3*a+l by omega];exact z
    exact .split (h:=l+1) (by omega) (by omega) (by omega)
      (by rw [show l+1-2=l-1 by omega];exact j)
      (by rw [show l+1-2=l-1 by omega];exact k) z
  have g : Trace P (3*a) (3*a+(l+1)) 2 := by
    rw [←Nat.add_assoc]
    exact .skip ((start l (by omega) (by omega) (by omega)).weaken (by omega))
      (by rw [u _ (by omega) (by omega)];omega)
  have m : ∀ j, l+1≤j → j≤t → j≤r → j%2=0 → Trace P (3*a) (3*a+j) 2 := by
    intro j h k w e
    apply g.extend (by omega) (by omega) (by omega) _ (by omega)
    intro z b y i
    rw [u _ (by omega) (by omega),u _ (by omega) (by omega)];omega
  by_cases v : t≤r
  · refine .right (u:=t-2) (.inl rfl) (m _ (by omega) (by omega) (by omega) (by omega))
      ?_ ?_ (by intro z j w; omega) <;> rw [u _ (by omega) (by omega)] <;> omega
  have e : r%2=0 := by
    by_cases y : r%2=1
    · have :=guard (by omega) y;omega
    omega
  have w : Trace P (3*a) (3*a+r+1) 3 :=
    .skip ((m r (by omega) (by omega) (by omega) e).weaken (by omega))
      (by rw [u _ (by omega) (by omega)];omega)
  apply Returns.left
  apply w.extend (by omega) (by omega) (by omega) _ (by omega)
  intro z j f i
  rw [u _ (by omega) (by omega),u _ (by omega) (by omega)];omega

#print axioms mask
end
end NearPass.Switch
