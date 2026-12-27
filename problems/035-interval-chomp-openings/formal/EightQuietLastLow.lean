import EightQuietLastShape
namespace Interval.Eight.Last
noncomputable section
open Quiet Cube
set_option maxHeartbeats 2900000
set_option maxRecDepth 18000
variable {a m n i j b d h l t w x y z r K W g u v : Nat} {P Q:Board} {B:Data} {J:Mark}

theorem face_bits : ∀ u:Fin 64, ∀ i:Fin 19, (4095 + 8192*u.val).testBit i.val ↔
    (i.val<12 ∨ 13≤i.val ∧ u.val.testBit (i.val-13)) := by decide +kernel

theorem smallBit (h:i<6) : (m%64).testBit i ↔ m.testBit i := by
  change (m%2^6).testBit i ↔ _
  rw [Nat.testBit_mod_two_pow,Bool.and_eq_true,decide_eq_true_eq,and_iff_right h]

theorem Seen.view (s:Seen a P m) (lo:31≤a) : View a P (face m) := by
  constructor
  · unfold face;omega
  intro i q
  have h:=face_bits ⟨m%64,Nat.mod_lt _ (by decide)⟩ ⟨i,q⟩
  dsimp only at h
  rw [face,h]
  by_cases n:i<13
  · rw [s.row _ (by unfold cell;split <;>omega)];unfold cell;split <;>omega
  rw [or_iff_right (by omega),and_iff_right (by omega),smallBit (by omega),
      s.slots _ (by omega),show seat a (i-13)=cell a i by unfold seat cell;(repeat' split) <;>omega]

theorem Seen.many (s:Seen a P m) (lo:31≤a) : 3≤pop P 6 (a-16) := by
  rw [popfull (by intro z _ r;exact (s.row _ (by omega)).mpr (by omega))];omega

theorem arithmetic (h:y<6) :
    aim m y <64 ∧ aim m y%2^y=m%64%2^y ∧
    spare y (aim m y)=spare y ((m>>>6)%64) := by
  unfold aim spare
  have : y=0 ∨ y=1 ∨ y=2 ∨ y=3 ∨ y=4 ∨ y=5 := by omega
  rcases this with h|h|h|h|h|h <;> subst y <;> omega

theorem firstBits : ∀ (l:Fin 64) (y:Fin 6),
    child (4095+8192*l.val) y.val = paint y.val l.val := by decide +kernel

theorem lastBits : ∀ (l:Fin 64) (y:Fin 6) (i:Fin 7),
    (spare y.val l.val).testBit i.val ↔ l.val.testBit i.val ∧ y.val≤i.val := by decide +kernel

theorem Seen.tail (s:Seen a P m) (lo:31≤a) (h:y<6) :
    Jet.digits (cut a 8 P y) (2*a-7) 7=spare y (aim m y) := by
  let v:=(m>>>6)%64
  have b:v<64:=Nat.mod_lt _ (by decide)
  have e:= (arithmetic (m:=m) h).2.2
  rw [e]
  apply Nat.eq_of_testBit_eq
  intro i
  by_cases l:i<7
  · apply Bool.eq_iff_iff.mpr
    have k:=lastBits ⟨v,b⟩ ⟨y,h⟩ ⟨i,l⟩
    dsimp only at k
    rw [Jet.digBit _ _ l,k,cut]
    by_cases g:i<6
    · unfold v
      rw [smallBit g,Nat.testBit_shiftRight,s.slots _ (by omega),
          show seat a (6+i)=2*a-7+i by unfold seat;(repeat' split) <;>omega]
      apply and_congr_right;intro;unfold D;omega
    have z:=s.cap (2*a-7+i)
    have z':v.testBit i=false:=Nat.testBit_lt_two_pow
      (Nat.lt_of_lt_of_le b (Nat.pow_le_pow_right (by decide:0<2) (show 6≤i by omega)))
    rw [z'];exact iff_of_false (fun p=>by have := z p.1;omega) (fun p=>Bool.false_ne_true p.1)
  have pw:=Nat.pow_le_pow_right (by decide:0<2) (show 7≤i by omega)
  have sp:spare y v<2^7:=by unfold spare;omega
  exact (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (Jet.width _ _ _) pw)).trans
    (Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le sp pw)).symm

theorem Seen.low (s:Seen a P m) (lo:31≤a) (thin:Thin a J W) (h:y<6) :
    Loss a 8 J (cut a 8 P y) ↔ hot W m y := by
  apply thin h (arithmetic h).1 (s.front.cutAt (Nat.zero_le _)) _ _ _ (s.tail lo h)
  · intro i l r;rw [cut,s.row i (by omega)];unfold D;omega
  · rintro z ⟨p,x⟩;have :=s.cap z p;unfold D at x;omega
  · exact fun b=>b.2 (.inl rfl)
  have l:y<19:=by omega
  have e:cell a y=y:=by unfold cell;rw [ite_eq_left h]
  have q:= (s.view lo).hit lo l (((s.view lo).sees l e).mpr ((s.row _ (by omega)).mpr (by omega)))
  have k:=firstBits ⟨m%64,Nat.mod_lt _ (by decide)⟩ ⟨y,h⟩
  dsimp only at k
  rw [e,face,k] at q
  unfold paint at *
  rw [(arithmetic h).2.1];exact q
#print axioms Seen.low
end
end Interval.Eight.Last

