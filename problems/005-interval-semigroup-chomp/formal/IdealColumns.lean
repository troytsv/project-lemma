import PhysicalSymbolic

namespace IntervalChomp.Periodic.Symbolic.Columns

structure Pack (width : Nat) where
  size : Nat
  col : Fin width → Nat

def emptyPack (width : Nat) : Pack width := ⟨1,fun _ => 0⟩

/-- Concatenate the columns of two smaller ideal families. In the upper half
the choice of the pivot forces every predecessor still in the carrier. -/
def join {w : Nat} (forced : Nat) (low high : Pack w) : Pack w :=
  ⟨low.size + high.size, fun i =>
    low.col i % 2^low.size |||
      ((if forced.testBit i then 2^high.size-1 else high.col i) <<< low.size)⟩

def Closed {w : Nat} (rel : Fin w → Fin w → Bool) (u : Nat) (p : Fin w → Bool) : Prop :=
  (∀ i, p i = true → u.testBit i = true) ∧
    ∀ i j : Fin w, p i = true → u.testBit j = true → rel i j = true → p j = true

def Covers {w : Nat} (rel : Fin w → Fin w → Bool) (u : Nat) (t : Pack w) : Prop :=
  ∀ p, Closed rel u p → ∃ j < t.size, ∀ i, (t.col i).testBit j = p i

theorem empty {w} (rel : Fin w → Fin w → Bool) : Covers rel 0 (emptyPack w) := by
  intro p hp
  refine ⟨0,by simp [emptyPack],?_⟩
  intro i
  have z : p i = false := Bool.eq_false_iff.mpr (fun hi => by simpa using hp.1 i hi)
  simp [emptyPack,z]

theorem split {w} {rel : Fin w → Fin w → Bool} {u l r f : Nat} {L R : Pack w} (d : Fin w)
    (leq : ∀ i : Fin w, l.testBit i = (u.testBit i && decide (i ≠ d)))
    (feq : ∀ i : Fin w, f.testBit i = (u.testBit i && rel d i))
    (req : ∀ i : Fin w, r.testBit i = (u.testBit i && !f.testBit i))
    (hl : Covers rel l L) (hr : Covers rel r R) : Covers rel u (join f L R) := by
  intro p h
  cases hd : p d with
  | false =>
    have hLow : Closed rel l p := by
      constructor
      · intro i hi
        have ne : i ≠ d := fun he => by subst i; simp [hd] at hi
        rw [leq, Bool.and_eq_true_iff]; exact ⟨h.1 i hi,decide_eq_true ne⟩
      · intro i j hi hj hij
        exact h.2 i j hi (Bool.and_eq_true_iff.mp ((leq j).symm.trans hj)).1 hij
    obtain ⟨j,hj,col⟩ := hl p hLow
    refine ⟨j,show j < L.size + R.size by omega,?_⟩
    intro i
    simp [join,Nat.testBit_shiftLeft,hj,show ¬j ≥ L.size by omega,col]
  | true =>
    let q (i : Fin w) := p i && r.testBit i
    have hf (i : Fin w) (hi : f.testBit i = true) : p i = true := by
      have e := Bool.and_eq_true_iff.mp ((feq i).symm.trans hi)
      exact h.2 d i hd e.1 e.2
    have hHigh : Closed rel r q := by
      constructor
      · intro i hi
        exact (Bool.and_eq_true_iff.mp hi).2
      · intro i j hi hj hij
        exact Bool.and_eq_true_iff.mpr ⟨h.2 i j (Bool.and_eq_true_iff.mp hi).1
          (Bool.and_eq_true_iff.mp ((req j).symm.trans hj)).1 hij,hj⟩
    obtain ⟨j,hj,col⟩ := hr q hHigh
    refine ⟨L.size+j,show L.size+j < L.size+R.size by omega,?_⟩
    intro i
    have b (i : Fin w) : f.testBit i = false → q i = p i := by
      intro hi
      cases eq : p i
      · simp [q,eq]
      · simp [q,eq,req,hi,h.1 i eq]
    cases hi : f.testBit i
    · simp [join,hi,Nat.testBit_shiftLeft,col,b i hi]
    · simp [join,hi,hf i hi,Nat.testBit_shiftLeft,hj]

def pred (a k w : Nat) (d e : Fin w) : Bool :=
  decide (e.val ≤ d.val) && sem a k (d.val - e.val)

def lookup {w} (P : Pack w) (d : Nat) : Nat :=
  if h : d < w then P.col ⟨d,h⟩ else 0

theorem physical {w a k x u : Nat} {P : Pack w} (ha : 0 < a)
    (hgen : ∀ d, w ≤ d → Generated a k d)
    (carrier : ∀ i : Fin w, u.testBit i = (gap a k i && av a k (x+i)))
    (certificate : Covers (pred a k w) u P)
    {C : Set Nat} (hc : LegalSuffix a k x C) :
    ∃ j, (2^P.size-1).testBit j = true ∧ ∀ d, (lookup P d).testBit j = assignment C d := by
  let p (i : Fin w) := assignment C i
  have hClosed : Closed (pred a k w) u p := by
    constructor
    · intro i hi
      have hiC := (assignment_spec C i).mp hi
      rw [carrier,Bool.and_eq_true]
      exact ⟨(gap_spec ha).mpr (hc.1 _ hiC).1,(av_spec ha).mpr (hc.1 _ hiC).2⟩
    · intro i j hi hj hrel
      have hj' := Bool.and_eq_true_iff.mp ((carrier j).symm.trans hj)
      have hrel' := Bool.and_eq_true_iff.mp hrel
      exact (assignment_spec C j).mpr (hc.2 ((assignment_spec C i).mp hi)
        ((gap_spec ha).mp hj'.1) ((av_spec ha).mp hj'.2)
        (of_decide_eq_true hrel'.1) ((sem_spec ha).mp hrel'.2))
  obtain ⟨j,hj,col⟩ := certificate p hClosed
  refine ⟨j,by simp [hj],?_⟩
  intro d
  by_cases hd : d < w
  · simpa [lookup,hd,p] using col ⟨d,hd⟩
  · have absent : assignment C d = false := Bool.eq_false_iff.mpr (fun hin =>
      (hc.1 d ((assignment_spec C d).mp hin)).1.2 (hgen _ (by omega)))
    simp [lookup,hd,absent]

end IntervalChomp.Periodic.Symbolic.Columns
