import TinyFiveQuiet
namespace Interval.Rotor
open Verify

/-- Unroll exactly one more copy of the repeating pair at the start of the tail. -/
abbrev plus (F : Form) : Form := 
  { F with
    tail := F.tail+2
    right := by have:=F.right; omega
    delayBound := by have:=F.delayBound; omega }

def repeatPair (F : Form) (B : Matrix) : Matrix :=
  fun j => B (if j < F.head+2 then j else j-2)

/-- At zero repetitions the first edge of the loop is unreachable. -/
def withoutPair (F : Form) (B : Matrix) : Matrix :=
  fun j => if j=F.head then 0 else B j

variable {F : Form} {a k b d i j : Nat} {H : Nat → Nat} {family : Nat → Matrix}

/-- Moving the repeat boundary changes the template but not a word. -/
theorem repack {G : Form} {other : Nat → Matrix}
    (equal : ∀ k j, j<a → other k (stage G a j)=family k (stage F a j)) :
    predicts G other a = predicts F family a := by
  funext k H
  unfold predicts
  suffices h : ∀ n, n≤a → eval (dfa G (other k) a) k H n 1 = eval (dfa F (family k) a) k H n 1 by
    rw [h a (Nat.le_refl _)]
  intro n
  induction n with
  | zero => intro _;rfl
  | succ n ih =>
    intro hn
    rw [eval,eval,ih (by omega)]
    unfold dfa step
    rw [equal k n (by omega)]

theorem unroll (ha : Fits (plus F) a) (rule : WordRule F a (predicts F family a)) :
    WordRule (plus F) a (predicts (plus F) (fun k => repeatPair F (family k)) a) := by
  have eq (k j) (_ : j<a) :
      repeatPair F (family k) (stage (plus F) a j)=family k (stage F a j) := by
    change 2*F.c≤a ∧ F.head+(F.tail+2)≤a ∧ a%2=(F.head+(F.tail+2))%2 at ha
    unfold repeatPair
    congr 1
    unfold stage span plus
    dsimp only
    (repeat' split) <;> omega
  rw [repack (family:=family) (F:=F) (other:=fun k=>repeatPair F (family k)) eq]
  exact rule

theorem noLoop (ha : F.head+F.tail=a) (rule : WordRule F a (predicts F family a)) :
    WordRule F a (predicts F (fun k => withoutPair F (family k)) a) := by
  have eq (k j) (_ : j<a) :
      withoutPair F (family k) (stage F a j)=family k (stage F a j) := by
    apply ite_eq_right
    unfold stage span
    (repeat' split) <;> omega
  rw [repack (family:=family) (F:=F) (other:=fun k=>withoutPair F (family k)) eq]
  exact rule

namespace Scan

theorem rightLegal (ha : Fits F a) (hd : d ≤ F.tail) (hj : j<a)
    (hole : k=1 → i+F.c≤a) (early : k=b → i<a-d) (crop : Cropped F a k i b (a-d) H) :
    legal F k b (span F-d) (stage F a j) (pos F i j) (H j-k) := by
  have := F.lower
  have := F.right
  have endCol := stage_right ha hj (w:=F.c-1) (by omega)
  have bound := stage_right ha hj hd
  have startCol : stage F a j < span F-d ↔ j<a-d := by omega
  unfold legal
  simp only [limit_real ha hj, startCol]
  obtain ⟨lo,top⟩ := crop j hj
  refine ⟨?_,?_,top⟩
  · intro h
    have : i=j := by unfold pos at h; split at h <;> omega
    constructor <;> omega
  · intro l u
    apply lo
    unfold pos at l u
    by_cases h : j≤i
    · rw [ite_eq_left h] at l
      omega
    · rw [ite_eq_right h] at u
      omega

variable {B D : Matrix}
theorem rightFollows (ha : Fits F a) (ht : d ≤ F.tail)
    (hole : k=1 → i+F.c≤a) (early : k=b → i<a-d)
    (ok : Good F a k H) (crop : Cropped F a k i b (a-d) H)
    (checked : check F k b (span F-d) B D = true) (hj : j≤a) :
    ∃ r, present F D (stage F a j) r (eval (dfa F B a) k H j 1) (pos F i j) = true := by
  simp only [check,Bool.and_eq_true] at checked
  induction j with
  | zero =>
    rw [stage_zero ha]
    have hb : pos F i 0 < F.c+1 := by simp only [pos, Nat.zero_le, ↓reduceIte]; omega
    exact ⟨_,atEvery checked.1.1 hb⟩
  | succ j ih =>
    have lt : j<a := by omega
    obtain ⟨r,seen⟩ := ih (by omega)
    simp only [present,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at seen
    have stepOK := atEvery (atEvery checked.1.2 (stage_lt ha lt)) seen.1.1
    have h := ok.2.2.1 j lt
    have edge := at4 stepOK (show H j-k < 4 by omega)
    have leg := rightLegal ha ht lt hole early crop
    simp only [jump,seen.1.2,seen.2,leg,↓reduceIte,Bool.and_eq_true] at edge
    rw [eval]
    rcases next_real (i:=i) ha lt with eq|⟨e,eq⟩
    · rw [eq]
      exact ⟨_,present_next edge.1 (stage_next ha lt)⟩
    · have h := edge.2
      rw [ite_eq_left e] at h
      rw [eq]
      exact ⟨_,present_next h (stage_next ha lt)⟩

theorem rightExcludes (ha : Fits F a) (ht : d ≤ F.tail)
    (hole : k=1 → i+F.c≤a) (early : k=b → i<a-d)
    (ok : Good F a k H) (crop : Cropped F a k i b (a-d) H)
    (checked : check F k b (span F-d) B D = true) :
    eval (dfa F B a) k H a 1 ≠ 1 := by
  obtain ⟨r,h⟩ := rightFollows ha ht hole early ok crop checked (Nat.le_refl a)
  rw [stage_end ha] at h
  simp only [present,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at h
  have last := atEvery ((Bool.and_eq_true _ _).mp checked).2 h.1.1
  intro e
  simp only [h.1.2,e,bne_self_eq_false] at last
  contradiction

end Scan

theorem rightSilence (ha : Fits F a) (rule : WordRule F a (predicts F family a))
    (hb : b≤F.last) (hd : d≤F.tail) (pos : 0<d) (delay : b=F.last → a-d+F.delay≤a+1)
    (test : ∀ k, 1≤k → k≤b → ∃ D, Scan.check F k b (span F-d) (family k) D = true) :
    Silent a F.c (Physical.Board a F.c) (b*a+(a-d)) := by
  rintro P f x small ⟨live,loss⟩
  obtain ⟨k,i,hi,rfl⟩ := coords ha x
  have ta : a-d<a := by omega
  have ix := (row_mono hi ta).mp small
  obtain ⟨l,hole⟩ := (square ha hi).mp (f.1 _ live)
  have early : k=b → i<a-d := by omega
  obtain ⟨H,ok,rep,crop⟩ := front_word ha f (by omega) l (by omega) hi
    (fun eq => by have := delay (by omega); omega) small live
  obtain ⟨D,checked⟩ := test k l (by omega)
  exact Scan.rightExcludes ha hd hole early ok crop checked ((loss_iff ha rule ok rep).mp loss)

#print axioms rightSilence
#print axioms unroll
#print axioms noLoop
end Interval.Rotor
