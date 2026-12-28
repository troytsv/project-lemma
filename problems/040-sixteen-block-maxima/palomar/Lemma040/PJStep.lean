module

public import Lemma040.OccRoute
public import Lemma040.MDCone
public import Lemma040.PJChart

@[expose] public section

namespace Cov.PreJoin
open Road Pack

/-- The literal join. The separate consumers need no link table to use it.
    A cut is on the representative followed by the original parent. -/
def Paid (A cuts : List Nat) (goals : List (List Nat)) : Prop :=
  Occ.Covered A cuts goals ∧ cuts.all (MinDual.cut 10 1560 A) = true

theorem Paid.transfer {A cuts goals} (step : Paid A cuts goals)
    {x : Nat} (g : Good A x) :
    (∃ w ∈ cuts, Cone.dominates A x (low w) ∧
      MinDual.Cert 10 1560 (x :: A) (denom w) (ys A w)) ∨
    ∃ T ∈ goals, Renamed (x :: A) T := by
  rcases step.1 x g with ⟨w,hw,d⟩ | hit
  · obtain ⟨diag,proof⟩ := (MinDual.cut_iff _ _ _ w).mp (List.all_eq_true.mp step.2 w hw)
    exact .inl ⟨w,hw,d,MinDual.reuse g diag d proof⟩
  exact .inr hit

/-- Use one shared target. Keep the exact old masks for coefficient order. -/
def joint (src dst : Tree) (i : Nat) (A cuts links : List Nat) : Bool :=
  (src.find i == some A) && (Occ.check A dst cuts links && cuts.all (MinDual.cut 10 1560 A))

structure Selected (src dst : Tree) (i : Nat) (A cuts links : List Nat) : Prop where
  source : src.find i = some A
  paid : Paid A cuts dst.rows
  images : links.all (Road.imageOK A dst) = true

theorem select {src dst i A cuts links}
    (h : joint src dst i A cuts links = true) :
    Selected src dst i A cuts links := by
  obtain ⟨eq,rest⟩ := Bool.and_eq_true_iff.mp h
  obtain ⟨verified,bills⟩ := Bool.and_eq_true_iff.mp rest
  exact ⟨eq_of_beq eq,⟨Occ.route verified, bills⟩,(Bool.and_eq_true_iff.mp verified).2⟩

/-- Read either a concrete transported certificate or a correctly indexed
    physical target, even if the supplied copy has different labels and order.
    The aligned parent's rows need only agree up to permutation under pullback. -/
theorem Selected.fromCopy {src dst i A cuts links} (step : Selected src dst i A cuts links)
    {n b c rows goals} (before : Slice n 0 b src rows)
    (after : Slice (n+1) 0 c dst goals)
    {U : List Nat} {x : Nat} (h : Rows U) (r : Renamed U A) (add : Good U x) :
    (∃ f, Transport.Bij f ∧ Good A (Transport.push f x) ∧
      Transport.pull f (Transport.push f x) = x ∧ (A.map (Transport.pull f)).Perm U ∧
      ∃ w ∈ cuts, MinDual.Cert 10 1560 (Transport.push f x :: A) (denom w) (ys A w)) ∨
    ∃ j T, dst.find j = some T ∧ goals[j]? = some T ∧
      Question.legal T ∧ T.length = n+1 ∧ Renamed (x :: U) T := by
  have shape := before.fetch step.source
  obtain ⟨f,bf,g,back,perm,aug⟩ := Occ.align r h shape.1.1 add
  rcases step.paid.transfer g with ⟨w,hw,_,cert⟩ | ⟨T,ht,e⟩
  · exact .inl ⟨f,bf,g,back,perm,w,hw,cert⟩
  obtain ⟨⟨legal,len⟩,j,_,_,hit⟩ := Tree.readback after.valid T ht
  exact .inr ⟨j,T,hit,(after.full.2.2.2.1 j).symm.trans hit,legal,len,aug.trans e⟩

/-- A selected path is an existence check in the physical graph, independent
    of whether any particular weighting survives the inequalities. -/
def Edge (A B : List Nat) : Prop :=
  Question.legal A ∧ Question.legal B ∧ B.length = A.length + 1 ∧
    ∃ x, Good A x ∧ Renamed (x :: A) B

inductive Reach : List Nat → Prop
  | root : Reach []
  | next {A B} : Reach A → Edge A B → Reach B

theorem Reach.legal {A} (h : Reach A) : Question.legal A := by
  cases h with
  | root => exact ok_family (by decide +kernel : ok [] = true)
  | next _ e => exact e.2.1

/-- Identify the concrete image via the full address, including target order. -/
theorem Selected.hop {src dst i A cuts links}
    (step : Selected src dst i A cuts links)
    {n b c rows goals} (before : Slice n 0 b src rows)
    (after : Slice (n+1) 0 c dst goals)
    {w j : Nat} {B : List Nat}
    (pick : w ∈ links) (atKey : w >>> 80 = j)
    (nextKey : dst.find j = some B)
    (valid : ok (low w :: A) = true) :
    Edge A B := by
  have all := ok_family valid
  have good : Good A (low w) :=
    ⟨all.2.1 _ (.head _), (List.nodup_cons.mp all.1.1).1,
      fun a ha => all.2.2 _ (.head _) a (.tail _ ha)⟩
  have hit := List.all_eq_true.mp step.images w pick
  unfold Road.imageOK at hit
  rw [atKey,nextKey] at hit
  have old := before.fetch step.source
  have nextRow := after.fetch nextKey
  have len : B.length = A.length + 1 := by rw [old.2.1, nextRow.2.1]
  exact ⟨old.1,nextRow.1,len,low w,good,rename_sound hit⟩

/-- A complete layer would need a paid step for *each* source member.
    No such inference is drawn from isolated selected steps. -/
def Layer (src dst : Tree) : Prop :=
  ∀ A ∈ src.rows, ∃ cuts, Paid A cuts dst.rows

theorem leaf {k A dst cuts} (step : Paid A cuts (Tree.rows dst)) :
    Layer (.leaf k A) dst := by
  intro B hb
  obtain rfl : B = A := List.mem_singleton.mp hb
  exact ⟨cuts, step⟩

theorem fork {k l r dst} (a : Layer l dst) (b : Layer r dst) : Layer (.fork k l r) dst := by
  intro A h
  exact (List.mem_append.mp h).elim (a A) (b A)

end Cov.PreJoin
