import EightQuietOpen
namespace Interval.Eight.Quiet
noncomputable section
open Cube
set_option maxRecDepth 12000
set_option maxHeartbeats 2200000
variable {a j t x y z i n b r d m w : Nat} {P Q : Board} {J : Mark}

theorem common {B : Data} (lo:31≤a) (o:a%2=1) (law : Law a J B)
    (verified : (set0 B).all (checkStep B)=true) (pass : Pass B w)
    (l:14≤j) (u:j≤a-3) (t:y=2 ∨ y=3)
    (row:∀ z,z<a → (P z ↔ z≠j)) (cap:∀ z,P z→z<a+j) (gone:¬P a)
    (guard : j=a-3 → P (a+2) → P (2*a-4) → P (a+1))
    (ok : w≤min 5 (a-3-j)) :
    Play a 8 J true (cut a 8 P y) := by
  classical
  let Q:=cut a 8 P y
  let d:=min 5 (a-3-j)
  let p:=decide (Q (a+1))
  let q:=decide (Q (a+2))
  let b:=decide (Q (2*a-5))
  let c:=decide (Q (2*a-4))
  have v:=setup lo l u t row cap gone (show d=min 5 (a-3-j) from rfl)
    p q b c (by simp only [p,Q,decide_eq_true_eq]) (by simp only [q,Q,decide_eq_true_eq])
    (by simp only [b,Q,decide_eq_true_eq]) (by simp only [c,Q,decide_eq_true_eq])
  obtain ⟨cnt,popH⟩:=parity lo o l u t row (show d=min 5 (a-3-j) from rfl)
  have bound:=pass ⟨y-2,by omega⟩ ⟨d,by unfold d;omega⟩ p q b c
  simp only [show y-2+2=y by omega] at bound

  have hyp : q → y=3 := by
    simp only [q,decide_eq_true_eq,Q,cut,D];omega
  have hb : b → y=2 ∧ d≤1 := by
    simp only [b,decide_eq_true_eq,Q,cut,D]
    rintro ⟨h,k⟩;have :=cap _ h;unfold d;omega
  have hc : c → d=0 := by
    simp only [c,decide_eq_true_eq,Q,cut,D]
    rintro ⟨h,k⟩;have :=cap _ h;unfold d;omega
  have hg : q → c → p := by
    simp only [p,q,c,decide_eq_true_eq,Q,cut,D]
    rintro ⟨x,k⟩ ⟨z,_⟩;have :=cap _ z
    exact ⟨guard (by omega) x z,by omega⟩
  obtain ⟨h1,h2,h3⟩:=bound ok hyp hb hc hg
  have l1 : reply p q b c <21:=by omega
  refine .pick ((v.pos lo l1).mp h2) ?_
  have step:=v.step lo l1 h2
  split at h3
  · next h=>
      rw [ite_eq_left h] at popH
      exact law.floor step.low (by rw [timeEq lo l1 (by omega)];omega)
        (terminal step h3.1 h3.2.1) (by rw [timeEq lo l1 (by omega)];exact popH) h3.2.2
  next h=>
    rw [ite_eq_right h] at popH
    exact win lo law verified step (by rw [timeEq lo l1 (by omega)];exact cnt)
      (by rw [timeEq lo l1 (by omega)];exact popH) h3

theorem narrow (lo:31≤a) (o:a%2=1) {j y : Nat} {P:Board}
    (l:14≤j) (u:j≤a-3) (t:y=2 ∨ y=3)
    (row:∀ z,z<a → (P z ↔ z≠j)) (cap:∀ z,P z→z<a+j) (gone:¬P a)
    (guard : j=a-3 → P (a+2) → P (2*a-4) → P (a+1)) :
    Play a 8 (Head.trigger a) true (cut a 8 P y) :=
  common lo o (headLaw lo) checkHead passHead l u t row cap gone guard (Nat.zero_le _)

#print axioms narrow

end
end Interval.Eight.Quiet

