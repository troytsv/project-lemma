import WeftSound
import WeftGrid

namespace Interval.Rotor.Weft
open Verify
set_option maxHeartbeats 1200000
def ones : Nat := 0x10001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001000100010001

theorem oneAt {a : Nat} (h : Size a) : seed ones a = 1 := by
  have full : every (fun i => seed ones i == 1) 53 = true := by decide +kernel
  exact eq_of_beq (atEvery (p:=fun i => seed ones i == 1) full (show a<53 from Nat.lt_succ_of_le h.2.1))

variable {a k q d p : Nat} {family : Nat → Matrix} {H : Nat → Nat}

inductive Rows (family : Nat → Matrix) (k : Nat) : Nat → Nat → Prop where
  | init {d : Nat} (s : DomainOK (family k) k d) : Rows family k (k-3) d
  | add {q d p : Nat} (old : Rows family k q d)
      (row : verified k (q+1) (family k) (family (min k (q+1))) d p) :
      Rows family k (q+1) p

theorem lowFalse (hk : Range k a) (op : Opens (family k) k)
    (lo : k+3≤(model a).last) {i : Nat} (hi : i<a) (e : k=1→i+6≤a) :
    ¬label family a k (Start.word (model a) a k i) := by
  intro v
  have t:=(op a hk i hi e).mp v
  unfold ordinary at t
  obtain ⟨w,_⟩:=hk
  have :=w.1
  change k+3 ≤ if a<28 then 16 else 17 at lo
  split at lo
  · have :=Nat.mul_le_mul_right a (show k≤13 by omega)
    omega
  have :=Nat.mul_le_mul_right a (show k≤14 by omega)
  omega

theorem scan (ha : Size a) (opens : ∀ r, Range r a → Opens (family r) r)
    (g : Good (model a) a k H) (S : Rows family k q p) (bound : q≤k+2) :
    eval (tape (family k) a) k H a (seed p a) = 1 ↔
      ¬∃ r i, 1 ≤ r ∧ r ≤ q ∧ i<a ∧ (r=1 → i+(model a).c≤a) ∧ r<H i ∧
        label family a (min k r) (clipped (model a) a r i H) := by
  have hk : Range k a := ⟨ha,g.1,g.2.1⟩
  induction S with
  | init dom =>
    refine ⟨fun _ ⟨r,i,l,u,h,e,_,p⟩ => ?_,fun _ => dom a hk H g⟩
    have :=g.2.1
    have rh : Range r a := ⟨ha,l,by omega⟩
    apply lowFalse rh (opens r rh) (by omega) h e
    rw [show min k r=r by omega] at p
    unfold label at p ⊢
    rw [eval_congr (G:=Start.word (model a) a r i) _ _ _ _ (by
      intro j b;have :=(g.2.2.1 j b).1;unfold clipped Start.word cap;repeat' first | omega | split)] at p
    exact p
  | @add q d p prev row ih =>
    obtain ⟨R,J,cert⟩ := row
    have root : mainAt a R 0 (seed d a) (seed p a) (fun _ => 1) := by
      refine ⟨0,?_⟩
      exact cert.root a hk
    have n := narrow (laws cert hk) (fits ha) g (by omega) bound root
    have prevResult := ih (show q≤k+2 by omega)
    rw [n]
    refine (and_congr prevResult (Iff.rfl)).trans ?_
    constructor
    · rintro ⟨old,last⟩ ⟨r,i,h1,h2,rest⟩
      rcases Nat.lt_or_eq_of_le h2 with h | rfl
      · exact old ⟨r,i,h1,by omega,rest⟩
      · exact last ⟨i,rest⟩
    · intro no
      constructor
      · rintro ⟨r,i,h1,h2,rest⟩
        exact no ⟨r,i,h1,by omega,rest⟩
      · rintro ⟨i,rest⟩
        exact no ⟨q+1,i,by omega,by omega,rest⟩

theorem recurrence (ha : Size a) (opens : ∀ r, Range r a → Opens (family r) r)
    (allRows : ∀ k, Range k a → Rows family k (k+2) ones) :
    WordRule (model a) a (label family a) := by
  intro k H ok
  have v := scan ha opens ok (allRows k ⟨ha,ok.1,ok.2.1⟩) (Nat.le_refl _)
  rw [oneAt ha] at v
  exact v

#print axioms recurrence
end Interval.Rotor.Weft

