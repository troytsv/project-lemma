module

public import Lemma040.Prior

@[expose] public section

namespace Heavy.Global
set_option autoImplicit false

def Tagged (allow : Kind → Prop) (ops : List Op) : Prop :=
  ∀ k p, Op.exit k p ∈ ops → allow k

structure Opposed (F : List Nat) (C : Family → Prop) (allow : Kind → Prop) : Prop
    extends Stable F C where
  unpriced : ∀ P, C P → ¬Priced (fam F) P
  noPattern : ∀ P, C P → ¬Pattern allow P

/-- Each frame has its own implication. In particular, this does not assert
that a suspended parent already has true exclusions. -/
def StackOK (F : List Nat) (C : Family → Prop) : List Frame → Prop
  | [] => True
  | s :: ss => Settled F C s ∧ StackOK F C ss

variable {F : List Nat} {C : Family → Prop} {allow : Kind → Prop}

theorem if_success {b : Bool} {xs ys : List Frame}
    (h : (if b then some xs else none) = some ys) : b = true ∧ xs = ys := by
  cases b <;> simp_all

theorem unstep (root : Root F) (opp : Opposed F C allow)
    (op : Op) (tag : ∀ k p, op = .exit k p → allow k) (s : Frame) (ss out : List Frame)
    (act : step F op (s :: ss) = some out) (rest : StackOK F C out) :
    StackOK F C (s :: ss) := by
  have fact := take_step F s ss op out act
  cases op with
  | enter x =>
    obtain ⟨ok,rfl⟩ := if_success (b := canOpen F s x)
      (xs := s.child x :: s.next [x] :: ss) act
    rw [StackOK,StackOK] at rest
    exact ⟨use_entry root ok rest.1 rest.2.1,rest.2.2⟩
  | image p src =>
    obtain ⟨ok,rfl⟩ := if_success (b := transfer F s p src)
      (xs := Transported s p src :: ss) act
    rw [StackOK] at rest
    refine ⟨?_,rest.2⟩
    intro fit prior
    have perm := (unpackAnd (unpackAnd (unpackAnd (unpackAnd ok).1).1).1).1
    exact rest.1 ⟨fit.distinct,fit.apart,fit.size,fit.small⟩
      (use_image opp.toStable prior perm fact)
  | bundle J y q =>
    obtain ⟨ok,rfl⟩ := if_success (b := groupQuote F s J y q)
      (xs := s.next J :: ss) act
    rw [StackOK] at rest
    refine ⟨?_,rest.2⟩
    intro fit prior
    apply rest.1 ⟨fit.distinct,fit.apart,fit.size,fit.small⟩
    apply next_prior prior
    intro P hP pos x mem live
    exact opp.unpriced P hP
      (price_bundle root fit (opp.good P hP) pos (prior P hP pos) ok fact mem live)
  | pay q =>
    obtain ⟨_,rfl⟩ := if_success (b := lastQuote F s q) (xs := ss) act
    refine ⟨?_,rest⟩
    intro fit prior P hP pos
    exact opp.unpriced P hP (price_end root fit (opp.good P hP) pos (prior P hP pos) fact)
  | exit k p =>
    obtain ⟨ok,rfl⟩ := if_success (b := endCase F s k p) (xs := ss) act
    refine ⟨?_,rest⟩
    intro fit prior P hP pos
    have perm := (unpackAnd (unpackAnd ok).1).1
    exact opp.noPattern P hP
      (pattern_end root fit (opp.good P hP) pos (prior P hP pos) perm fact (tag k p rfl))

theorem backward (root : Root F) (opp : Opposed F C allow)
    (ops : List Op) (stack : List Frame) (tag : Tagged allow ops)
    (done : run F ops stack = some []) : StackOK F C stack := by
  induction ops generalizing stack with
  | nil =>
    rw [run,Option.some.injEq] at done
    subst stack
    exact True.intro
  | cons op ops ih =>
    rw [run] at done
    cases stack with
    | nil => simp [step] at done
    | cons s ss =>
      cases act : step F op (s :: ss) with
      | none => rw [act] at done; contradiction
      | some out =>
        rw [act] at done
        exact unstep root opp op (fun k p h => tag k p (List.mem_cons.mpr (Or.inl h.symm)))
          s ss out act (ih out (fun k p h => tag k p (List.mem_cons_of_mem op h)) done)

theorem eliminate {pages : List (List Op)} (ok : Checked F pages)
    (tag : Tagged allow pages.flatten) (opp : Opposed F C allow) : ∀ P, ¬C P := by
  obtain ⟨nd,size,small⟩ := checkedRoot F ok.root.2
  have root : Root F := ⟨ok.root.1,nd,size,small⟩
  have hh := backward root opp _ _ tag ok.closed
  rw [StackOK] at hh
  have fit : Fits F initial := by constructor <;> simp [initial,fam]
  have prior : Prior F C initial := by
    intro P _ _ x hx
    simp [Frame.deny,initial] at hx
  intro P hP
  apply hh.1 fit prior P hP
  intro x hx
  have here : x ∈ F := by simpa [initial,Frame.need] using hx
  exact (in_fours.mp ((opp.good P hP).chosen (in_fam.mpr ⟨x,here,rfl⟩))).1

/-- No invariance input is requested from an application. The integer
witnesses and the terminal embeddings themselves pull back. -/
theorem classify {pages : List (List Op)} {P : Family}
    (ok : Checked F pages) (tag : Tagged allow pages.flatten) (good : Eligible F P) :
    Priced (fam F) P ∨ Pattern allow P := by
  by_contra bad
  let C : Family → Prop := fun X => Eligible F X ∧ ¬(Priced (fam F) X ∨ Pattern allow X)
  have closed : Stable F C := by
    refine ⟨fun _ h => h.1,?_⟩
    intro e ef hf X hx
    have rev : send e.symm (fam F) = fam F := by
      have u := undo e (fam F)
      rwa [hf] at u
    refine ⟨stable_eligible hx.1 _ (unfix e ef) rev,?_⟩
    intro new
    apply hx.2
    rcases new with price | pat
    · left
      apply pull_price e.symm (unfix e ef)
      rwa [rev]
    · exact Or.inr (pull_pattern e.symm (unfix e ef) pat)
  have opp : Opposed F C allow :=
    ⟨closed,fun _ h p => h.2 (.inl p),fun _ h a => h.2 (.inr a)⟩
  exact eliminate ok tag opp P ⟨good,bad⟩

end Heavy.Global
