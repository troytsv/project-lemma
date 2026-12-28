module

public import Lemma040.PJStep

@[expose] public section

namespace Cov.PreJoin.All
open Road Pack

/-- The witnesses are indexed by consecutive destination addresses.
    Each pair gives a source address and a packed addition and relabelling. -/
def sweep (src dst : Tree) (lo : Nat) (ws : List (Nat × Nat)) : Bool :=
  match ws with
  | [] => true
  | (i,w) :: tail =>
    match src.find i with
    | none => false
    | some A =>
      ((w >>> 80) == lo) && (ok (low w :: A) &&
        (Road.imageOK A dst w && sweep src dst (lo+1) tail))

/-- Each address in the half-open interval has a physical predecessor.
    There is no assertion about weights or about a chosen list of paid steps. -/
def Incoming (src dst : Tree) (lo hi : Nat) : Prop :=
  ∀ j, lo ≤ j → j < hi → ∃ A ∈ src.rows, ∃ B, dst.find j = some B ∧ Edge A B

theorem incoming {n a b src dst rows goals lo ws}
    (before : Slice n 0 a src rows) (after : Slice (n+1) 0 b dst goals)
    (h : sweep src dst lo ws = true) :
    Incoming src dst lo (lo + ws.length) := by
  induction ws generalizing lo with
  | nil =>
    intro j lower upper
    rw [List.length_nil, Nat.add_zero] at upper
    exact False.elim (Nat.not_lt.mpr lower upper)
  | cons p tail ih =>
    obtain ⟨i,w⟩ := p
    rw [sweep] at h
    split at h
    · contradiction
    next A source =>
      obtain ⟨key,rest⟩ := Bool.and_eq_true_iff.mp h
      obtain ⟨valid,links⟩ := Bool.and_eq_true_iff.mp rest
      obtain ⟨image,more⟩ := Bool.and_eq_true_iff.mp links
      intro j lower upper
      by_cases first : j = lo
      · subst j
        have atKey : w >>> 80 = lo := eq_of_beq key
        unfold Road.imageOK at image
        rw [atKey] at image
        split at image
        · contradiction
        next B target =>
          have old := before.fetch source
          have newRow := after.fetch target
          have len : B.length = A.length + 1 := by rw [old.2.1, newRow.2.1]
          have fam := ok_family valid
          have good : Good A (low w) :=
            ⟨fam.2.1 _ (.head _), (List.nodup_cons.mp fam.1.1).1,
              fun x hx => fam.2.2 _ (.head _) x (.tail _ hx)⟩
          exact ⟨A,old.2.2.2,B,target,old.1,newRow.1,len,low w,good,rename_sound image⟩
      · rw [List.length_cons] at upper
        exact ih (lo := lo+1) more j (by omega) (by omega)

theorem meld {src dst a b c}
    (left : Incoming src dst a b) (right : Incoming src dst b c) :
    Incoming src dst a c := by
  intro j lower upper
  by_cases h : j < b
  · exact left j lower h
  exact right j (Nat.le_of_not_gt h) upper

theorem advance {n b} {src dst : Tree} {goals}
    (after : Slice n 0 b dst goals) (old : ∀ A ∈ src.rows, Reach A)
    (part : Incoming src dst 0 b) : ∀ B ∈ dst.rows, Reach B := by
  intro B hb
  obtain ⟨_,j,lower,upper,hit⟩ := Tree.readback after.valid B hb
  obtain ⟨A,ha,T,target,edge⟩ := part j lower upper
  have eq : T = B := Option.some.inj (target.symm.trans hit)
  subst T
  exact Reach.next (old A ha) edge

end Cov.PreJoin.All
