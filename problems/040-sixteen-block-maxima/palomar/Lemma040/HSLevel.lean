module

public import Lemma040.HSValue
public import Lemma040.PJStep

@[expose] public section

namespace Cov.HighSuffix
open Road Pack
set_option autoImplicit false

/-- Coverage and payment concern the same cuts. -/
structure Paid (A cuts : List Nat) (goals : List (List Nat)) : Prop where
  cover : Occ.Covered A cuts goals
  bills : cuts.all (MinDual.cut 11 1968 A) = true

theorem Paid.apply {A cuts goals} (p : Paid A cuts goals) {x : Nat} (hx : Good A x) :
    (∃ w ∈ cuts, Cone.dominates A x (low w) ∧
      MinDual.Cert 11 1968 (x :: A) (denom w) (ys A w)) ∨
    ∃ T ∈ goals, Renamed (x :: A) T := by
  rcases p.cover x hx with ⟨w,hw,le⟩ | target
  · obtain ⟨diag,c⟩ := (MinDual.cut_iff _ _ _ w).mp (List.all_eq_true.mp p.bills w hw)
    exact .inl ⟨w,hw,le,MinDual.reuse hx diag le c⟩
  exact .inr target

/-- The finite certificate. Every named continuation needs a certificate
    and the family grows by exactly one row. -/
inductive Derivation : List Nat → Prop where
  | price {A p b g} : Question.legal A → A.length ≤ 11 → Literal A p b g → Derivation A
  | branch {A cuts goals} : Question.legal A → A.length < 11 →
      Paid A cuts goals →
      (∀ B ∈ goals, List.length B = A.length + 1) →
      (∀ B ∈ goals, Derivation B) → Derivation A

theorem Derivation.legal {A} (h : Derivation A) : Question.legal A := by
  cases h with
  | price e _ _ => exact e
  | branch e _ _ _ _ => exact e

inductive Ticket where
  | price (key w : Nat)
  | branch (key : Nat) (cuts links : List Nat)

def Ticket.key : Ticket → Nat
  | .price j _ => j
  | .branch j _ _ => j

def quote (A : List Nat) (w : Nat) : Bool :=
  decide (w < 2^(16*18)) &&
  Heavy.HighSuffix.check A (decode 16 (w >>> 32)) (low w) (denom w)

theorem quote_sound {A w} (h : quote A w = true) :
    Literal A (decode 16 (w >>> 32)) (low w) (denom w) :=
  literal (Heavy.HighSuffix.sound _ _ _ _ (Bool.and_eq_true_iff.mp h).2)

def fan (A : List Nat) (dst : Tree) (cuts links : List Nat) : Bool :=
  Occ.check A dst cuts links && cuts.all (MinDual.cut 11 1968 A)

theorem fan_sound {A dst cuts links} (h : fan A dst cuts links = true) :
    Paid A cuts dst.rows := by
  obtain ⟨a,b⟩ := Bool.and_eq_true_iff.mp h
  exact ⟨Occ.route a,b⟩

/-- At the terminal layer only price tickets are admitted. -/
def approve (A : List Nat) (dst : Option Tree) : Ticket → Bool
  | .price _ w => decide (A.length ≤ 11) && quote A w
  | .branch _ cuts links =>
    match dst with
    | none => false
    | some t => decide (A.length < 11) && fan A t cuts links

def Ready (n : Nat) (s : Tree) : Prop :=
  ∀ A ∈ s.rows, A.length = n ∧ Derivation A

def Tail (n : Nat) (dst : Option Tree) : Prop :=
  ∀ t, dst = some t → Ready n t

theorem noTail (n : Nat) : Tail n none := by
  intro t h
  contradiction

theorem Ready.tail {n t} (h : Ready n t) : Tail n (some t) := by
  intro u e
  obtain rfl := Option.some.inj e
  exact h

theorem spend {A : List Nat} {dst c} (legal : Question.legal A)
    (below : Tail (A.length+1) dst) (pass : approve A dst c = true) : Derivation A := by
  cases c with
  | price k w =>
    obtain ⟨len,cert⟩ := Bool.and_eq_true_iff.mp pass
    exact .price legal (of_decide_eq_true len) (quote_sound cert)
  | branch k cuts links =>
    cases dst with
    | none => simp [approve] at pass
    | some t =>
      obtain ⟨len,cert⟩ := Bool.and_eq_true_iff.mp pass
      have ready := below t rfl
      exact .branch legal (of_decide_eq_true len) (fan_sound cert)
        (fun B hb => (ready B hb).1) (fun B hb => (ready B hb).2)

/-- Pair each source row with exactly one addressed ticket. -/
def scan (n : Nat) (src : Tree) (dst : Option Tree) :
    List (List Nat) → List Ticket → Bool
  | [], [] => true
  | A :: rows, c :: cs =>
    (src.find c.key == some A) && ((A.length == n) &&
      (ok A && (approve A dst c && scan n src dst rows cs)))
  | _, _ => false

theorem scan_sound {n : Nat} {src : Tree} {dst : Option Tree}
    {rows : List (List Nat)} {cs : List Ticket} (below : Tail (n+1) dst)
    (pass : scan n src dst rows cs = true) :
    ∀ A ∈ rows, A.length = n ∧ Derivation A := by
  induction rows generalizing cs with
  | nil => simp
  | cons A rows ih =>
    cases cs with
    | nil => simp [scan] at pass
    | cons c cs =>
      rw [scan] at pass
      obtain ⟨_,rest⟩ := Bool.and_eq_true_iff.mp pass
      obtain ⟨len,rest⟩ := Bool.and_eq_true_iff.mp rest
      obtain ⟨legal,rest⟩ := Bool.and_eq_true_iff.mp rest
      obtain ⟨paid,tail⟩ := Bool.and_eq_true_iff.mp rest
      intro B mem
      rcases List.mem_cons.mp mem with h | h
      · subst B
        have l : A.length = n := eq_of_beq len
        exact ⟨l,spend (ok_family legal) (by rw [l]; exact below) paid⟩
      · exact ih tail B h

theorem close {n : Nat} {src : Tree} {dst : Option Tree} {cs : List Ticket}
    (below : Tail (n+1) dst) (pass : scan n src dst src.rows cs = true) :
    Ready n src :=
  scan_sound below pass

theorem Ready.join {n i l r} (a : Ready n l) (b : Ready n r) :
    Ready n (.fork i l r) := by
  intro A mem
  exact (List.mem_append.mp mem).elim (a A) (b A)

end Cov.HighSuffix
