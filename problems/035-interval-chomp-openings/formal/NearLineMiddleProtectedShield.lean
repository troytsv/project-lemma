import NearLineMiddleProtectedShiftStart
namespace NearPass.Guarded
open Interval NearRim Band Hall
noncomputable section
variable {a c i j t b l m r x y z : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

structure Shield (a c j l : Nat) (P : Board) : Prop extends Frame a c P where
  start : (c-2)+(c-1)≤j
  stop : j≤a-3
  row : ∀ i, i<a → (P (a+i) ↔ i≠j)
  bound : ∀ z, P z → z<2*a+j ∨ 3*a+(j-(c-1))≤z ∧ z<3*a+j
  pos : 0<l
  even : l%2=0
  shape : l=c-2 ∨ l<c-4 ∧ k a c≤j ∧ (∀ z, P z → z<2*a+j)
  short : ∀ i, i<c-2 → (P (2*a+i) ↔ i≠l ∧ (l=c-2 ∨ i≠c-4))

namespace Shield

theorem le (u : Shield a c j l P) : l≤c-2 := by rcases u.shape with h|⟨h,_⟩ <;> omega

theorem before (u : Shield a c j l P) (v : i<l) : P (2*a+i) := by
  have := u.le
  apply (u.short i (by omega)).mpr
  rcases u.shape with g|⟨g,_⟩ <;> omega

theorem line (u : Shield a c j l P) (d : a≤z) (v : z<2*a) : P z ↔ z≠a+j := by
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le d; rw [u.row i (by omega)]; omega

theorem low (u : Shield a c j l P) (v : i<j) (w : i<a) : P (a+i) := (u.row i w).mpr (by omega)

theorem total (s : Size a c) (u : Shield a c j l P) : above a P%2=0 := by
  have := s.width; have := s.odd; have := u.stop
  unfold above
  have := cutCount (by omega) (by omega) (fun z => u.line (z:=z))
  omega

theorem prefixB (s : Size a c) (u : Shield a c j l P) (v : i≤c-2) : U a P i=i := by
  have := s.width; have := u.start
  unfold U;rw [popfull (fun z h d=>(u.line h (by omega)).mpr (by omega))];omega

theorem prefixC (u : Shield a c j l P) (v : i≤l) : T a P i=i := by
  unfold T
  rw [popfull (by intro z d w; obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le d;exact u.before (by omega))]
  omega

theorem parity (s : Size a c) (u : Shield a c j l P) :
    T a P (c-2)%2=0 ∧ T a P (c-3)%2=1 := by
  have := s.offset; have := s.even
  have eq : T a P (c-2)=T a P (c-3)+1 := by
    unfold T
    have q := (u.short (c-3) (by omega)).mpr (by rcases u.shape with g|⟨g,_⟩ <;> omega)
    rw [show 2*a+(c-2)=2*a+(c-3)+1 by omega,pop,ite_eq_left (by omega),bit1 q]
  rcases u.shape with g|⟨g,_⟩
  · rw [u.prefixC (by omega)] at eq;rw [u.prefixC (by omega)];omega
  have j1 := twoGaps (P:=P) (l:=2*a) (r:=2*a+(c-2)) (x:=2*a+l) (y:=2*a+(c-4))
    (by omega) (by omega) (by omega) (by
      intro z h d;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le h;rw [u.short _ (by omega)];omega)
  unfold T at *; omega

theorem free (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (u : Shield a c j l P) :
    AFree a c P := by
  have := s.width; have := s.offset; have := s.even; have := u.start;have := u.stop
  have b := u.low (i:=0) (by omega) (by omega)
  have el := u.prefixB s (i:=c-2) (by omega)
  apply classify s ll hl u.toFrame
  · rintro x v ⟨e,_,⟨_,m,_,mi,o⟩|⟨_,z,g,w⟩⟩
    · exact mi.2 0 (by omega) b
    by_cases i : x=c-2
    · subst x;omega
    have l : a+k a c+x≤2*a-2 := by unfold k; omega
    have p := (u.line (z:=2*a-2) (by omega) (by omega)).mpr (by omega)
    have n : cut a c P (2*a-1) (2*a-2) := survives p (by omega) (by omega)
    have q := dPop (a:=a) (c:=c) (l:=a+k a c+x) (r:=2*a) (by omega) (by omega) (by omega) w
    unfold H at g
    exact popVoid (show pop (cut a c P (2*a-1)) (a+k a c+x) (2*a)=0 by omega) l (by omega) n
  intro y _ h
  have := h.shortOdd; omega

end Shield
#print axioms Shield.free
end
end NearPass.Guarded
