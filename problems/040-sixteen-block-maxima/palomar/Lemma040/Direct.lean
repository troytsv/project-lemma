module

public import Lemma040.Balanced
public import Lemma040.Cone

@[expose] public section

namespace Road

open Cov Cov.Pack Cov.Cone Moves Std Lean.Grind

/-- Bits 0–15 are the added row. Each of the next sixteen nibbles names
    the image of an original label. All remaining bits form the global key. -/
def imageOK (A : List Nat) (s : Tree) (w : Nat) : Bool :=
  match s.find (w >>> 80) with
  | none => false
  | some T => renameOK (w >>> 16) (low w :: A) T

theorem image {A s w} (ok : imageOK A s w = true) :
    ∃ T ∈ s.rows, Renamed (low w :: A) T := by
  unfold imageOK at ok
  split at ok
  · contradiction
  next T key => exact ⟨T,Tree.member key,rename_sound ok⟩

def rule (p q : Nat) (A : List Nat) (s : Tree) (cuts images : List Nat) : Bool :=
  Cone.complete A cuts images && (cuts.all (Cone.test p q A) && images.all (imageOK A s))

/-- Same bad-mask cones as in Cov.Cone.sound. Every remaining image is
    checked against the entry it will actually use in the shared tree. -/
theorem route {p q A s cuts images} (h : rule p q A s cuts images = true) :
    Routes p q A s.rows := by
  intro x g
  obtain ⟨allx, rest⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨reject, good⟩ := Bool.and_eq_true_iff.mp rest
  have hx : (layer 16 4).testBit x = true := by
    rw [← g.1.2]; exact layer_hit g.1.1
  have eq := congrArg (fun y : Nat => y.testBit x) (eq_of_beq allx)
  change (layer 16 4 &&& (excluded A ||| (region A cuts ||| marks (images.map low)))).testBit x =
    (layer 16 4).testBit x at eq
  simp only [Nat.testBit_and, Nat.testBit_or, excluded_spec g, hx, Bool.true_and, Bool.false_or,
    Bool.or_eq_true] at eq
  rcases eq with cut | mapped
  · obtain ⟨n, hn, more⟩ := in_region cut
    have b := List.all_eq_true.mp reject n hn
    simp only [Cone.test, Bool.and_eq_true, decide_eq_true_eq, fastCoeff_eq, bound_eq] at b
    exact Or.inl ⟨_, _, reuse g b.1 more b.2⟩
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp (marks_hit mapped)
  exact Or.inr (image (List.all_eq_true.mp good n hn))

/-- Reuse the output validation once, without retesting every family for
    every parent. The premise is inclusive, the rejection gap is strict. -/
theorem step {p q P Q A s cuts images}
    (h : rule p q A s cuts images = true)
    (valid : Cov.ok A = true) (out : s.ready (A.length+1)) (gap : Q*p < q*P) :
    Step ⟨true,P,Q⟩ A s.rows := by
  have routes := route h
  have source := ok_family valid
  refine ⟨source,out,?_⟩
  intro U hu r x g M inst le pre add lt llt w b hw hb rows premise
  exact routes.fromCopyGE gap r hu source.1 x g w b hw hb rows premise

/-- A single physical codomain for every leaf, across arbitrarily many batches. -/
def over (c : Floor) (domain target : Tree) : Prop :=
  ∀ A ∈ domain.rows, Step c A target.rows

theorem atLeaf {c A i target} (step' : Step c A (Tree.rows target)) :
    over c (.leaf i A) target := by
  intro B hb
  obtain rfl : B = A := List.mem_singleton.mp hb
  exact step'

theorem atSplit {c k l r target} (left : over c l target) (right : over c r target) :
    over c (.fork k l r) target := by
  intro A h
  exact (List.mem_append.mp h).elim (left A) (right A)

theorem asBook {c n t target}
    (all : over c t target) (out : target.ready (n+1)) :
    Book c n t.rows target.rows :=
  ⟨fun A ha => ⟨target.rows,all A ha,fun {_} x => x⟩,out⟩

theorem compose {early late n left mid right}
    (p : over early left mid) (q : over late mid right)
    (domains : left.ready n) (targets : right.ready (n+2)) :
    ∀ X ∈ left.rows, two early late X right.rows := by
  intro X hx
  apply Moves.join (early := early) (late := late) (p X hx)
  · apply asBook q
    rw [(domains X hx).2]
    exact targets
  · exact fun {_} h => h

end Road
