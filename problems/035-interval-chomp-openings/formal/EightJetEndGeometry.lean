import EightJetEndTest
namespace Interval.Eight.Jet.End
open Current
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 2200000
variable {a x y z v i j k n m u r t d w : Nat} {P Q : Board} {K : Nat → Nat}

def pos (a i : Nat) := if i<11 then i else if i<25 then a-14+i else
    if i<27 then i-14 else if i<39 then 2*a-34+i else a+11
def Pick (a i x:Nat) := if i=26 then 12≤x ∧ x<a-12 else if i=39 then
    a+11≤x ∧ x<2*a-7 else x=pos a i

def band (a:Nat) (P:Board) := pop P 12 (a-12)
def mass (a:Nat) (P:Board) := pop P (a+11) (2*a-7)

def BoardRead (a:Nat) (P:Board) (m:Nat) :=
    ∀ i,i<39→i≠26→(m.testBit i ↔ P (pos a i))
structure Frame (a:Nat) (P:Board) (m:Nat) : Prop where
  cap:∀z,P z→initial a z ∧ z<2*a+5
  data:BoardRead a P m
  center:m.testBit 26 ↔ band a P%2=1
  stock:m.testBit 39 ↔ mass a P%2=1
  small:¬m.testBit 40 → mass a P=0

theorem slot (lo:31≤a) (z:initial a x) (t:x<2*a+5) : ∃ i,i<40 ∧ Pick a i x := by
  unfold initial hole at z
  by_cases h:x<11
  · exact ⟨x,by omega,by unfold Pick pos;repeat' first|omega|split⟩
  by_cases k:x=11
  · exact ⟨25,by decide,by unfold Pick pos;repeat' first|omega|split⟩
  by_cases v:x<a-12
  · exact ⟨26,by decide,by unfold Pick;repeat' first|omega|split⟩
  by_cases r:x<a+11
  · exact ⟨x-(a-14),by omega,by unfold Pick pos;repeat' first|omega|split⟩
  by_cases q:x<2*a-7
  · exact ⟨39,by decide,by unfold Pick;repeat' first|omega|split⟩
  exact ⟨x-(2*a-34),by omega,by unfold Pick pos;repeat' first|omega|split⟩

theorem testKeep : ∀ i j : Fin 40, j.val≠26→j.val≠39→
    ((keep i.val).testBit j.val ↔ ¬D 31 8 (pos 31 i.val) (pos 31 j.val)) := by
  unfold D;decide +kernel

theorem geometry (lo:31≤a) (h:i<40) (p:Pick a i x) (t:j<39) (r:j≠26) :
    D a 8 x (pos a j) ↔ D 31 8 (pos 31 i) (pos 31 j) := by
  unfold D;unfold Pick pos at *
  repeat' first|omega|split at p|split

theorem takeBit (i m j:Nat) : (move m i).testBit j ↔ m.testBit j ∧ (keep i).testBit j := by
  rw [move,Nat.testBit_and,Bool.and_eq_true]
theorem side : ∀ i:Fin 40, ((keep i.val).testBit 26 ↔ i.val≠26) ∧
    ((keep i.val).testBit 39 ↔ 11≤i.val ∧ i.val≠25 ∧ i.val≠39) ∧
    ((keep i.val).testBit 40 ↔ 11≤i.val ∧ i.val≠25 ∧ i.val≠26) := by decide +kernel

theorem BoardRead.after (b:BoardRead a P m) (lo:31≤a) (h:i<40) (p:Pick a i x) :
    BoardRead a (cut a 8 P x) (move m i) := by
  intro j t r
  rw [takeBit,b j t r,cut,geometry lo h p t r]
  exact and_congr_right fun _=>testKeep ⟨i,h⟩ ⟨j,by omega⟩ r (show j≠39 by omega)

theorem extract (l:i+n≤25) (b:BoardRead a P m)
    (s:∀ j,j<n→pos a (i+j)=x+j) : m/2^i%2^n=digits P x n := by
  apply Nat.eq_of_testBit_eq;intro j
  apply Bool.eq_iff_iff.mpr
  rw [Nat.testBit_mod_two_pow,Nat.testBit_div_two_pow,Nat.add_comm j,Bool.and_eq_true,decide_eq_true_eq]
  by_cases h:j<n
  · rw [and_iff_right h,b _ (by omega) (by omega),s _ h,digBit _ _ h]
  rw [Nat.testBit_lt_two_pow (Nat.lt_of_lt_of_le (width P x n) (Nat.pow_le_pow_right (by decide) (by omega)))]
  simp [h]
theorem BoardRead.signal (b:BoardRead a P m) (lo:31≤a) :
    trigger a P ↔ alarm m := by
  have l:=extract (i:=0) (n:=11) (x:=0) (by decide) b (by
    intro j h;unfold pos;repeat' first|omega|split)
  have r:=extract (i:=11) (n:=8) (x:=a-3) (by decide) b (by
    intro j h;unfold pos;repeat' first|omega|split)
  have k:=extract (i:=19) (n:=6) (x:=a+5) (by decide) b (by
    intro j h;unfold pos;repeat' first|omega|split)
  rw [trigger,←l,←r,←k];simp only [Nat.pow_zero,Nat.div_one];rfl

end
end Interval.Eight.Jet.End
