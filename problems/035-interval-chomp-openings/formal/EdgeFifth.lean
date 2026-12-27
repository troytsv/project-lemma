import EdgeFifthBoard
namespace Screen.DuoPass.EdgeFifth
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i u v x y : Nat} {P : Board}
set_option maxHeartbeats 1200000

theorem countStrip (u₀ : 3≤u)
    (alt : i=1 ∨ (4≤i ∧ (i%2=0 ∧ i≤u ∨ i%2=1 ∧ u<i)))
    (q : ∀ z, 4*a+1≤z → z<4*a+i → (P z ↔ z≠4*a+2 ∧ z≠4*a+u)) :
    pop P (4*a+1) (4*a+i)%2=0 := by
  rcases alt with rfl|⟨h,g⟩
  · rw [pop0 (by intros;omega)]
  have d := popDrop (l:=4*a+1) (r:=4*a+i) (P:=fun _=>True) (Q:=fun z=>z≠4*a+2)
    (x:=4*a+2) (by omega) (by omega) trivial (by intros;simp)
  rw [popfull (P:=fun _=>True) (by intros;trivial)] at d
  rcases g with g|g
  · rw [popEq (Q:=fun z=>z≠4*a+2) (by intro z l u;rw [q z l u];omega)];omega
  have :=popDrop (P:=fun z=>z≠4*a+2) (Q:=P) (l:=4*a+1) (r:=4*a+i) (x:=4*a+u)
    (by omega) (by omega) (by omega) q
  omega

theorem outer (s : Params a c r m) (h : 10≤m) (l : 3*m≤r) :
    ∀ x, outerMove a m x=3*a+m+2 → active a m x → bare a c x →
    (D a c x (5*a+1) ∨ D a c (outerMove a m x) (5*a+1)) →
    Loss a c off (clip (5*a) (duo a c (bare a c) x (outerMove a m x))) := by
  intro x g t _ _
  have :=s.length
  rw [g]
  unfold active at t
  have d : 3*a<x ∧ x≤3*a+m ∧ (x=3*a+1 ∨ (3*a+4≤x ∧ (x-3*a)%2=0)) := by
    unfold outerMove at g
    repeat' split at g
    all_goals omega
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  have f : hold a c (bare a c) := by
    have w := extendBoard (W:=nil) s h (by intro z p;exact False.elim p)
    rw [show augment (bare a c) nil=bare a c by funext z;simp [augment,nil]] at w
    exact w
  apply strip s h l f (by omega) (by omega)
  apply countStrip (u:=m) (by omega) (by omega)
  intro z y w
  have v : Physical.Board a c z := by
    rw [show z=2*a+(z-2*a) by omega]
    exact fullAfter (complete s) (by omega) _
  simp only [bare,board,nil,v,true_and,or_false];omega

theorem inner (s : Params a c r m) (h : 10≤m) (l : 3*m≤r) :
    ∀ u v, joints m u v → ∀ x, innerMove a m u v x=3*a+m+2 →
    bandMove a m x → strand a m u v x →
    Loss a c off (clip (5*a) (duo a c (upon a c (strand a m u v)) x (innerMove a m u v x))) := by
  intro u v t x g b _
  have :=s.length
  rw [g]
  have f := (strandClosed s h t).valid
  unfold bandMove at b
  unfold joints at t
  have d : 3*a+4≤x ∧ x≤3*a+m ∧
      ((x-3*a)%2=0 ∧ x≤3*a+u ∨ (x-3*a)%2=1 ∧ 3*a+u<x) := by
    unfold innerMove at g
    repeat' split at g
    all_goals omega
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  apply strip s h l f (by omega) (by omega)
  apply countStrip (u:=u) (by omega) (by omega)
  intro z y w
  have v : Physical.Board a c z := by
    rw [show z=2*a+(z-2*a) by omega]
    exact fullAfter (complete s) (by omega) _
  simp only [upon,strand,v,and_true];omega

#print axioms outer
#print axioms inner
end
end Screen.DuoPass.EdgeFifth
