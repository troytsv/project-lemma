module

public import Proof.PeelBox

@[expose] public section

namespace ThinWrap
namespace Peel

-- Exactly one vertex in each slice of a consecutive range, in slice order.
theorem sweep (A : V → Prop) (lo hi : Int) (idx : V → Int) (f : Int → V)
    (le : lo ≤ hi)
    (inside : ∀ i, lo ≤ i → i ≤ hi → A (f i) ∧ idx (f i) = i)
    (full : ∀ p, A p → lo ≤ idx p ∧ idx p ≤ hi ∧ p = f (idx p))
    (step : ∀ i, lo ≤ i → i < hi → diag (f i) (f (i+1))) :
    Rope A (f lo) (f hi) := by
  have built : ∀ n : Nat, lo + (n : Int) ≤ hi →
      Rope (fun p => A p ∧ idx p ≤ lo + (n : Int)) (f lo) (f (lo + (n : Int))) := by
    intro n
    induction n with
    | zero =>
      intro _
      have z : lo + ((0 : Nat) : Int) = lo := by omega
      rw [z]
      refine (point (f lo)).same ?_ rfl rfl
      intro p
      constructor
      · intro eq
        change p = f lo at eq
        subst p
        obtain ⟨hp,hidx⟩ := inside lo (by omega) le
        exact ⟨hp, by omega⟩
      · intro hp
        obtain ⟨low,_,eq⟩ := full p hp.1
        have cap := hp.2
        have eqlo : idx p = lo := by omega
        rw [eqlo] at eq
        exact eq
    | succ n ih =>
      intro bound
      let j : Int := lo + (n.succ : Int)
      have jnext : j = lo + (n : Int) + 1 := by simp only [j] <;> omega
      obtain ⟨hj,atj⟩ := inside j (by omega) bound
      have link : diag (f (lo + (n : Int))) (f j) := by
        rw [jnext]
        exact step _ (by omega) (by omega)
      have extended := (ih (by omega)).join (point (f j)) (by
        intro p hp eq
        change p = f j at eq
        subst p
        have cap := hp.2
        omega) link
      refine extended.same ?_ rfl rfl
      intro p
      change (A p ∧ idx p ≤ lo + (n : Int) ∨ p = f j) ↔ A p ∧ idx p ≤ j
      constructor
      · rintro (⟨a,b⟩ | eq)
        · exact ⟨a, by omega⟩
        · subst p
          exact ⟨hj, by omega⟩
      · rintro ⟨a,b⟩
        by_cases prev : idx p ≤ lo + (n : Int)
        · exact Or.inl ⟨a,prev⟩
        · have eq := (full p a).2.2
          have eqj : idx p = j := by omega
          rw [eqj] at eq
          exact Or.inr eq
  have finish : lo + ((hi-lo).toNat : Int) = hi := by omega
  have allSteps := built (hi-lo).toNat (by omega)
  rw [finish] at allSteps
  exact allSteps.same (fun p => ⟨fun h => h.1, fun h => ⟨h,(full p h).2.1⟩⟩) rfl rfl

def flat (row lo hi : Int) (p : V) : Prop :=
  lo ≤ p.2 ∧ p.2 ≤ hi ∧ row ≤ p.1 ∧ p.1 ≤ row+1 ∧ (p.1+p.2)%2=1

def tall (col lo hi : Int) (p : V) : Prop :=
  lo ≤ p.1 ∧ p.1 ≤ hi ∧ col ≤ p.2 ∧ p.2 ≤ col+1 ∧ (p.1+p.2)%2=1

theorem flatRun {row lo hi : Int} {s t : V} (hs : flat row lo hi s)
    (ht : flat row lo hi t) (ls : s.2=lo) (rt : t.2=hi) : Rope (flat row lo hi) s t := by
  simp only [flat] at hs ht
  let f : Int → V := fun i => (row+(1-row-i)%2,i)
  have run : Rope (flat row lo hi) (f lo) (f hi) := by
    refine sweep _ lo hi Prod.snd f (by omega) ?_ ?_ ?_
    · intro i low high
      refine ⟨?_, rfl⟩
      simp only [f,flat] <;> omega
    · intro p hp
      simp only [flat] at hp
      refine ⟨hp.1,hp.2.1,?_⟩
      apply Prod.ext <;> simp only [f] <;> omega
    · intro i _ _
      refine ⟨?_, Or.inl rfl⟩
      simp only [f] <;> omega
  refine run.same (fun _ => Iff.rfl) ?_ ?_
  · apply Prod.ext <;> simp only [f] <;> omega
  · apply Prod.ext <;> simp only [f] <;> omega

theorem tallRun {col lo hi : Int} {s t : V} (hs : tall col lo hi s)
    (ht : tall col lo hi t) (ls : s.1=lo) (rt : t.1=hi) : Rope (tall col lo hi) s t := by
  simp only [tall] at hs ht
  let f : Int → V := fun i => (i,col+(1-col-i)%2)
  have run : Rope (tall col lo hi) (f lo) (f hi) := by
    refine sweep _ lo hi Prod.fst f (by omega) ?_ ?_ ?_
    · intro i low high
      refine ⟨?_, rfl⟩
      simp only [f,tall] <;> omega
    · intro p hp
      simp only [tall] at hp
      refine ⟨hp.1,hp.2.1,?_⟩
      apply Prod.ext <;> simp only [f] <;> omega
    · intro i _ _
      refine ⟨Or.inl rfl, ?_⟩
      simp only [f] <;> omega
  refine run.same (fun _ => Iff.rfl) ?_ ?_
  · apply Prod.ext <;> simp only [f] <;> omega
  · apply Prod.ext <;> simp only [f] <;> omega

def box (a w : Int) (p : V) : Prop :=
  a ≤ p.1 ∧ p.1 < a+w+2 ∧ a ≤ p.2 ∧ p.2 < a+w ∧ (p.1+p.2)%2=1

def rim (a w : Int) (p : V) : Prop :=
  (flat a (a+1) (a+w-1) p ∨ tall a (a+1) (a+w) p) ∨ flat (a+w) (a+1) (a+w-1) p

-- The exposed part on three sides. The parity at each turn assigns its
-- corner to exactly one sweep.
theorem rimRun (a w : Int) (hw : 3 ≤ w) (odd : w%2=1) :
    Rope (rim a w) (a+1,a+w-1) (a+w,a+w-1) := by
  have top : Rope (flat a (a+1) (a+w-1)) (a,a+1) (a+1,a+w-1) := by
    apply flatRun <;> simp only [flat] <;> omega
  have side : Rope (tall a (a+1) (a+w)) (a+1,a) (a+w,a) := by
    apply tallRun <;> simp only [tall] <;> omega
  have base : Rope (flat (a+w) (a+1) (a+w-1)) (a+w+1,a+1) (a+w,a+w-1) := by
    apply flatRun <;> simp only [flat] <;> omega
  have upper := top.reverse.join side (by
    intro p hp hq
    simp only [flat,tall] at hp hq
    omega) ⟨Or.inl rfl, Or.inr rfl⟩
  exact upper.join base (by
    intro p hp hq
    simp only [flat,tall] at hp hq
    omega) ⟨Or.inl rfl, Or.inl rfl⟩

def endRow (a w : Int) : Int := if w=1 then a+1 else a+3

-- Translation by the same amount in both coordinates preserves parity.
-- At width five the translated inner path is just a single point.
theorem peel (a w : Int) (hw : 1 ≤ w) (odd : w%2=1) :
    Rope (box a w) (a+1,a+w-1) (endRow a w,a+w-1) := by
  by_cases one : w=1
  · subst w
    refine (point (a+1,a)).same ?_ ?_ ?_
    · intro p
      constructor
      · intro eq
        change p = (a+1,a) at eq
        subst p
        simp only [box] <;> omega
      · intro hp
        simp only [box] at hp
        apply Prod.ext <;> omega
    · apply Prod.ext <;> omega
    · simp [endRow] <;> omega
  have outer := rimRun a w (by omega) odd
  by_cases three : w=3
  · refine outer.same ?_ rfl ?_
    · intro p
      simp only [rim,flat,tall,box]
      omega
    · simp [endRow,one] <;> omega
  have right : Rope (tall (a+w-2) (a+4) (a+w-1)) (a+4,a+w-2) (a+w-1,a+w-2) := by
    apply tallRun <;> simp only [tall] <;> omega
  have tail : Rope (tall (a+w-2) (a+2) (a+3)) (a+2,a+w-2) (a+3,a+w-1) := by
    apply tallRun <;> simp only [tall] <;> omega
  have around := outer.join right.reverse (by
    intro p hp hq
    simp only [rim,flat,tall] at hp hq
    omega) (by simp only [diag] <;> omega)
  have inner := (peel (a+2) (w-4) (by omega) (by omega)).reverse
  have inside := around.join inner (by
    intro p hp hq
    simp only [rim,flat,tall,box] at hp hq
    omega) (by
    by_cases tiny : w-4=1 <;> simp [diag,endRow,tiny] <;> omega)
  have joined := inside.join tail (by
    intro p hp hq
    simp only [rim,flat,tall,box] at hp hq
    omega) ⟨Or.inr rfl, Or.inl (by omega)⟩
  refine joined.same ?_ rfl ?_
  · intro p
    simp only [rim,flat,tall,box]
    omega
  · simp [endRow,one]
termination_by w.toNat
decreasing_by omega

end Peel

theorem wrap (w : Int) (hw : 3 ≤ w) (odd : w%2=1) :
    ∃ E : V → V → Prop, Path (cell w) (1,w-1) (3,w-1) E := by
  have h : Peel.Rope (cell w) (1,w-1) (3,w-1) := by
    refine (Peel.peel 0 w (by omega) odd).same ?_ ?_ ?_
    · intro p
      simp [Peel.box,cell]
    · simp
    · have ne : w ≠ 1 := by omega
      simp [Peel.endRow,ne]
  exact h.path (by intro eq; have e := congrArg Prod.fst eq; simp at e)

end ThinWrap
