import TinyFiveSpec
namespace Interval.Rotor
noncomputable section
variable {F:Form} {a k b t i j p q r : Nat} {H : Nat → Nat} {P : Board}
variable {L : Nat → (Nat → Nat) → Prop}
set_option maxHeartbeats 1200000
set_option maxRecDepth 4000

theorem Fits.region (ha:Fits F a) : Region a F.c := by
  have := F.lower;unfold Fits at ha;unfold Region;omega

theorem Fits.pos (ha:Fits F a) : 0<a := by
  have :=ha.region;unfold Region at this;omega

theorem cap_le : cap F a i j ≤ 3 := by
  unfold cap;repeat' split <;> try omega

theorem cap_self : cap F a i i = 0 := ite_eq_left rfl

theorem cap_pos (h:i≠j) : 0<cap F a i j := by
  unfold cap;repeat' split <;> try omega

theorem row_lt (hi:i<a) (d:q<p) : q*a+i<p*a+j := by
  have :=Nat.mul_le_mul_right a d
  rw [Nat.succ_mul] at this;omega

theorem row_mono (hi:i<a) (hj:j<a) :
    q*a+i<p*a+j ↔ q<p ∨ q=p ∧ i<j := by
  rcases Nat.lt_trichotomy q p with d|rfl|d
  · exact iff_of_true (row_lt hi d) (.inl d)
  · omega
  have : p*a+j<q*a+i:=row_lt hj d
  omega

theorem removal (ha:Fits F a) (hi:i<a) (hj:j<a) :
    D a F.c (q*a+i) (p*a+j) ↔ q+cap F a i j ≤ p := by
  have :=ha.region;unfold Region at this
  by_cases less:p<q
  · have : p*a+j<q*a+i:=row_lt hj less
    unfold D;omega
  by_cases more:q+3≤p
  · have le:=Nat.mul_le_mul_right a more
    rw [Nat.add_mul] at le
    have :=cap_le (F:=F) (a:=a) (i:=i) (j:=j)
    unfold D;omega
  rcases (show p=q ∨ p=q+1 ∨ p=q+2 by omega) with rfl|rfl|rfl
  · unfold D cap;repeat' split <;> try omega
  · rw [Nat.add_mul];unfold D cap;repeat' split <;> try omega
  rw [Nat.add_mul];unfold D cap;repeat' split <;> try omega

theorem adjacent (ha:Fits F a) (lt:i<j) (u:j<a) :
    (j+F.c≤a+i → D a F.c (p*a+i) ((p+1)*a+j)) ∧
    (i+F.c≤j → D a F.c (p*a+j) ((p+2)*a+i)) := by
  have :=ha.pos
  rw [Nat.add_mul,Nat.add_mul];unfold D;omega

theorem cap_bounds (ha:Fits F a) (hr:r<a) (lt:i<j) (u:j<a) :
    (j+F.c≤a+i → cap F a r j ≤ cap F a r i +1) ∧
    (i+F.c≤j → cap F a r i ≤ cap F a r j +2) := by
  have top (x) (l:x<a) : D a F.c (0*a+r) ((cap F a r x)*a+x) :=
    (removal ha hr l).mpr (by omega)
  constructor
  · intro d
    have le:=D.trans (top i (by omega)) ((adjacent ha lt u).1 d)
    have :=(removal ha hr u).mp le;omega
  intro d
  have le:=D.trans (top j u) ((adjacent ha lt u).2 d)
  have :=(removal ha hr (show i<a by omega)).mp le;omega

#print axioms removal
#print axioms cap_bounds
end
end Interval.Rotor
