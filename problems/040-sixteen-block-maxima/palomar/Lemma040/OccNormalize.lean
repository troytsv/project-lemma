module

public import Lemma040.Question
public import Lemma040.OccWhole
public import Lemma040.OccPlane
public import Lemma040.OccSwap

@[expose] public section

namespace Cov.Occ

open Transport

/-- In every class of labels with equal old incidences, the occupied labels
    form an initial segment in the natural order, even for the all-zero class. -/
def Initial (A : List Nat) (x : Nat) : Prop :=
  ∀ i j : Nat, i < j → j < 16 → (∀ r ∈ A, r.testBit i = r.testBit j) →
    x.testBit j = true → x.testBit i = true

theorem initial_iff {A : List Nat} {x : Nat} : Initial A x ↔ ¬ Inversion A x := by
  constructor
  · rintro h ⟨i,j,lt,hj,s,lo,up⟩
    exact Bool.false_ne_true (lo.symm.trans (h i j lt hj s up))
  intro h i j lt hj s up
  by_cases b : x.testBit i = true
  · exact b
  exact False.elim (h ⟨i,j,lt,hj,s,Bool.eq_false_iff.mpr b,up⟩)

private theorem swap_fixes {A : List Nat} {i j : Nat}
    (s : ∀ r ∈ A, r.testBit i = r.testBit j) : Fixes A (swap i j) := by
  intro r hr k _
  unfold swap
  split
  · subst k
    exact s r hr
  split
  · subst k
    exact (s r hr).symm
  rfl

private theorem chain {f g : Nat → Nat} (b : Bij f) (c : Bij g) :
    Bij (fun i => g (f i)) := by
  refine ⟨fun i hi => c.bound _ (b.bound i hi), ?_, ?_⟩
  · intro i j hi hj h
    exact b.inj i j hi hj (c.inj _ _ (b.bound i hi) (b.bound j hj) h)
  intro j hj
  obtain ⟨k,hk,eq⟩ := c.sur j hj
  obtain ⟨i,hi,e⟩ := b.sur k hk
  exact ⟨i,hi,(congrArg g e).trans eq⟩

private theorem push_chain {f g : Nat → Nat} (b : Bij f) (c : Bij g) (x : Nat) :
    push (fun i => g (f i)) x = push g (push f x) := by
  apply low_ext (below _) (below _)
  intro k hk
  obtain ⟨i,hi,rfl⟩ := (chain b c).sur k hk
  exact (sendBit (chain b c) x hi).symm.trans
    ((sendBit b x hi).trans (sendBit c _ (b.bound i hi)))

/-- A single physical permutation suffices, independently of row size,
    intersection hypotheses, or any weights. -/
theorem reduce (A : List Nat) (x : Nat) (bx : x < 2^16) :
    ∃ f, Bij f ∧ Fixes A f ∧ Initial A (push f x) ∧ push f x ≤ x := by
  induction x using Nat.strongRecOn with
  | ind x ih =>
    by_cases bad : Inversion A x
    · obtain ⟨i,j,lt,hj,s,lo,up⟩ := bad
      have b := swap_bij (Nat.lt_trans lt hj) hj
      have t := swap_fixes s
      have dec := swap_strict bx lt hj lo up
      obtain ⟨g,c,m,z,le⟩ := ih _ dec (below _)
      refine ⟨_, chain b c, ?_, ?_⟩
      · exact fun r hr a ha => (t r hr a ha).trans (m r hr _ (b.bound _ ha))
      rw [push_chain b c]
      exact ⟨z, Nat.le_trans le (Nat.le_of_lt dec)⟩
    have b : Bij id := ⟨fun _ h => h, fun _ _ _ _ h => h, fun i hi => ⟨i, hi, rfl⟩⟩
    have e : push id x = x :=
      low_ext (below _) bx (fun _ h => (sendBit b x h).symm)
    refine ⟨id,b,fun _ _ _ _ => rfl,?_⟩
    rw [e]
    exact ⟨initial_iff.mpr bad, Nat.le_refl _⟩

/-- Every genuine addition has an initial representative with the same contact
    row and an exact label isomorphism. No assumption on the parent is needed. -/
theorem normalize {A : List Nat} {x : Nat} (gx : Good A x) :
    ∃ y, Good A y ∧ Initial A y ∧ y ≤ x ∧ Renamed (x :: A) (y :: A) ∧
      ∀ a ∈ A, coeff y a = coeff x a := by
  obtain ⟨f,b,s,z,le⟩ := reduce A x gx.1.1
  exact ⟨push f x, push_good b s gx, z, le, copy b s x, fun _ ha => contact b s x ha⟩

/-- Independent physical signature. The same mapping works with any choice of
    further rows and preserves their sizes and every pair intersection exactly. -/
theorem physical {A : List Nat} {x : Nat}
    (h : Question.ordinary A) (hx : Question.size4 x)
    (fresh : x ∉ A) (met : ∀ a ∈ A, Question.share x a) :
    ∃ f, Bij f ∧ Fixes A f ∧ Initial A (push f x) ∧ push f x ≤ x ∧
      Good A (push f x) ∧
      (∀ r : Nat, count 16 (push f r) = count 16 r) ∧
      (∀ r t : Nat, count 16 (push f r &&& push f t) = count 16 (r &&& t)) ∧
      ∀ R : List Nat, let U := (x :: A) ++ R
                      let V := (push f x :: A) ++ R.map (push f)
                      U.map (push f) = V ∧ Question.same U V ∧
                      (Question.ordinary U → Question.ordinary V) ∧
                      (Question.legal U → Question.legal V) := by
  obtain ⟨f,b,s,z,le⟩ := reduce A x hx.1
  refine ⟨f,b,s,z,le,push_good b s ⟨hx,fresh,met⟩,push_count b,push_both b,?_⟩
  intro R
  dsimp only
  rw [← whole b s h x R]
  exact ⟨rfl, push_same b _, fun u => push_rows b u, fun u => push_family b u⟩

end Cov.Occ
