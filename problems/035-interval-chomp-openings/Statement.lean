import ReadEvery
import ReadCaps
import ReadMenu
import ReadStrand
import ReadRayLengths
import ReadBlind
import PosetReplies

/-!
# Problem 035 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `Physical.equiv`. -/
def claim_positive_board : Prop :=
  ∀ {a c x : Nat}, c < a →
    ((JournalSix.S a c x ∧ x ≠ 0 ∧
      JournalSix.Wins a c .B (fun y => JournalSix.S a c y ∧
        ¬ ∃ d, JournalSix.S a c d ∧ y = x+d)) ↔
    ((0 < x ∧ (∃ parts : List Nat, parts.sum = x ∧ ∀ g ∈ parts, a ≤ g ∧ g ≤ 2*a - c)) ∧
      Physical.Lost a c (fun y => (0 < y ∧ Physical.Sum a c y) ∧
        (y < x ∨ ¬ (∃ parts : List Nat, parts.sum = y - x ∧ ∀ g ∈ parts, a ≤ g ∧ g ≤ 2*a - c)))))

/-- Proof: `CheckEvery.raw`. -/
def claim_all_offsets : Prop :=
  (∀ a c : Nat, 0 < c → c < a → 4*c ≤ a+3 →
    (JournalSix.Wins a c .A (JournalSix.S a c) ↔
      (c%2 = 1 ∧ a%2 = 1) ∨ c = 6 ∨ (c = 8 ∧ a%2 = 0) ∨ (c%2 = 0 ∧ 10 ≤ c)) ∧
    (JournalSix.Wins a c .B (JournalSix.S a c) ↔
      (c%2 = 1 ∧ a%2 = 0) ∨ c = 2 ∨ c = 4 ∨ (c = 8 ∧ a%2 = 1)) ∧
    (∀ x : Nat,
      (0 < x ∧ (∃ parts : List Nat, parts.sum = x ∧ ∀ g ∈ parts, a ≤ g ∧ g ≤ 2*a - c) ∧
        Physical.Lost a c (fun y => (0 < y ∧ Physical.Sum a c y) ∧
          (y < x ∨ ¬ (∃ parts : List Nat, parts.sum = y - x ∧ ∀ g ∈ parts, a ≤ g ∧ g ≤ 2*a - c)))) ↔
      (c%2 = 1 ∧ a%2 = 1 ∧ a ≤ x ∧ x ≤ 2*a-c ∧ x%2 = 1) ∨
      (c = 6 ∧ ((a%2 = 1 ∧ x = 11*a-8) ∨ (a%2 = 0 ∧ x = 16*a-26))) ∨
      (c%2 = 0 ∧ 8 ≤ c ∧ a%2 = 0 ∧ (x = 15*a-4*c-1 ∨ x = 16*a-4*c-2)) ∨
      (c%2 = 0 ∧ 10 ≤ c ∧ a%2 = 1 ∧ ∃ j : Nat, j+1 < c/2 ∧ x = 15*a-2*c-2+2*j))) ∧
  (∀ c : Nat, 0 < c →
    ((∃ b : Nat, ∀ a : Nat, b ≤ a →
      (JournalSix.Wins a c .A (JournalSix.S a c) ↔ a%2 = 1 ∧ c%2 = 1)) ↔
      c%2 = 1 ∨ c = 2 ∨ c = 4)) ∧
  (∀ c t : Nat, 6 ≤ c → c%2 = 0 →
    ((∀ a : Nat, c < a → t ≤ a →
      (JournalSix.Wins a c .A (JournalSix.S a c) ↔ c ≠ 8 ∨ a%2 = 0)) ↔ 4*c ≤ t+3)) ∧
  (∀ c : Nat, 6 ≤ c → c%2 = 0 →
    JournalSix.Wins (4*c-4) c .B (JournalSix.S (4*c-4) c) ∧
    ¬ ∃ x, Physical.start (4*c-4) c x)

/-- Proof: `Interval.Atlas.sharp`. -/
def claim_sharp_thresholds : Prop :=
  ∀ c t : Nat, 6 ≤ c → c%2 = 0 →
    ((∀ a : Nat, c < a → t ≤ a →
      (JournalSix.Wins a c .A (JournalSix.S a c) ↔
        (c%2 = 1 ∧ a%2 = 1) ∨ c = 6 ∨ (c = 8 ∧ a%2 = 0) ∨ (10 ≤ c ∧ c%2 = 0))) ↔
      4*c ≤ t+3) ∧
    ((∀ a : Nat, c < a → t ≤ a → ∀ x : Nat, Physical.start a c x ↔
      (a%2 = 1 ∧ c%2 = 1 ∧ a ≤ x ∧ x+c ≤ 2*a ∧ x%2 = 1) ∨
      (c = 6 ∧ ((a%2 = 1 ∧ x+8 = 11*a) ∨ (a%2 = 0 ∧ x+26 = 16*a))) ∨
      (c%2 = 0 ∧ 8 ≤ c ∧ a%2 = 0 ∧ (x+4*c+1 = 15*a ∨ x+4*c+2 = 16*a)) ∨
      (c%2 = 0 ∧ 10 ≤ c ∧ a%2 = 1 ∧ 15*a ≤ x+2*c+2 ∧ x+c+6 ≤ 15*a ∧ x%2 = 1)) ↔
      4*c ≤ t+3)

/-- Proof: `CheckLarge.winner`. -/
def claim_large_offset_winners : Prop :=
  ∀ {a c : Nat}, 10 ≤ c → 4*c ≤ a+3 →
    (JournalSix.Wins a c .A (JournalSix.S a c) ↔ c%2 = 0 ∨ a%2 = 1) ∧
    (JournalSix.Wins a c .B (JournalSix.S a c) ↔ c%2 = 1 ∧ a%2 = 0)

/-- Proof: `CheckSix.raw`. -/
def claim_offset_six : Prop :=
  (∀ a x : Nat, (a%2 = 1 ∧ 15 ≤ a) ∨ (a%2 = 0 ∧ 22 ≤ a) →
    ((0 < x ∧ (∃ parts : List Nat, parts.sum = x ∧ ∀ g ∈ parts, a ≤ g ∧ g ≤ 2*a - 6) ∧
       Physical.Lost a 6 (fun y => (0 < y ∧ Physical.Sum a 6 y) ∧
         (y < x ∨ ¬ (∃ parts : List Nat, parts.sum = y - x ∧ ∀ g ∈ parts, a ≤ g ∧ g ≤ 2*a - 6)))) ↔
      x = (if a%2 = 1 then 11*a-8 else 16*a-26))) ∧
  (JournalSix.Wins 20 6 .B (JournalSix.S 20 6) ∧ ¬ ∃ x, Physical.start 20 6 x) ∧
  (∀ t : Nat, (∀ a : Nat, 6 < a → t ≤ a → ∃ x, Physical.start a 6 x) ↔ 21 ≤ t)

/-- Proof: `CheckEven.raw`. -/
def claim_even_multiplicity : Prop :=
  ∀ a c : Nat, 8 ≤ c → 4*c ≤ a+2 → a%2 = 0 → c%2 = 0 → ∀ x : Nat,
    (0 < x ∧ (∃ parts : List Nat, parts.sum = x ∧ ∀ g ∈ parts, a ≤ g ∧ g ≤ 2*a - c) ∧
      Physical.Lost a c (fun y => (0 < y ∧ Physical.Sum a c y) ∧
        (y < x ∨ ¬ (∃ parts : List Nat, parts.sum = y - x ∧ ∀ g ∈ parts, a ≤ g ∧ g ≤ 2*a - c)))) ↔
    x+4*c+1 = 15*a ∨ x+4*c+2 = 16*a

/-- Proof: `CheckGrowing.raw`. -/
def claim_odd_multiplicity : Prop :=
  ∀ a c : Nat, 10 ≤ c → 3*c+1 ≤ a → a%2 = 1 → c%2 = 0 → ∀ x : Nat,
    (0 < x ∧ (∃ parts : List Nat, parts.sum = x ∧ ∀ g ∈ parts, a ≤ g ∧ g ≤ 2*a - c) ∧
      Physical.Lost a c (fun y => (0 < y ∧ Physical.Sum a c y) ∧
        (y < x ∨ ¬ (∃ parts : List Nat, parts.sum = y - x ∧ ∀ g ∈ parts, a ≤ g ∧ g ≤ 2*a - c)))) ↔
    ∃ j : Nat, j+1 < c/2 ∧ x = 15*a-2*c-2+2*j

/-- Proof: `CheckStrand.raw`. -/
def claim_preceding_odd_multiplicity : Prop :=
  ∀ a c : Nat, 10 ≤ c → c%2 = 0 → a+1 = 3*c → ∀ x : Nat,
    (0 < x ∧ (∃ parts : List Nat, parts.sum = x ∧ ∀ g ∈ parts, a ≤ g ∧ g ≤ 2*a - c) ∧
      Physical.Lost a c (fun y => (0 < y ∧ Physical.Sum a c y) ∧
        (y < x ∨ ¬ (∃ parts : List Nat, parts.sum = y - x ∧ ∀ g ∈ parts, a ≤ g ∧ g ≤ 2*a - c)))) ↔
    ∃ j : Nat, j+2 < c/2 ∧ x = 12*a-c+2*j

/-- Proof: `CheckCaps.raw`. -/
def claim_search_bounds : Prop :=
  (∀ a b : Nat,
    ((∀ c : Nat, 0 < c → c < a → 4*c ≤ a+3 →
      JournalSix.Wins a c .A (JournalSix.S a c) → ∃ x, x ≤ b ∧ JournalSix.opening a c x) ↔
      (if a%2 = 0 then if 22 ≤ a then 16*a-26 else 0
       else if 37 ≤ a then 15*a-22 else if 21 ≤ a then 11*a-8
            else if 3 ≤ a then a else 0) ≤ b) ∧
    ((∀ c : Nat, 0 < c → c < a → 4*c ≤ a+3 →
      ∀ x, JournalSix.opening a c x → x ≤ b) ↔
      (if a%2 = 0 then if 22 ≤ a then 16*a-26 else 0
       else if 37 ≤ a then 15*a-16 else if 21 ≤ a then 11*a-8
            else if 3 ≤ a then 2*a-1 else 0) ≤ b)) ∧
  (∀ a c x : Nat, 0 < c → c < a → 4*c ≤ a+3 → JournalSix.opening a c x →
    x+26 ≤ 16*a ∧ (x+26 = 16*a ↔ c = 6 ∧ a%2 = 0))

/-- Proof: `Physical.monoid`. -/
def claim_sum_model : Prop :=
  ∀ {a c x : Nat}, c < a →
    (JournalSix.S a c x ↔ ∃ parts : List Nat, parts.sum = x ∧
      ∀ g ∈ parts, a ≤ g ∧ g ≤ 2*a - c)

/-- Proof: `Interval.member`. -/
def claim_interval_elements : Prop :=
  ∀ {a c : Nat}, 0 < c ∧ c < a ∧ 2*c ≤ a+1 → ∀ z : Nat,
    JournalSix.S a c z ↔ z = 0 ∨ (a ≤ z ∧ z+c ≤ 2*a) ∨ 2*a ≤ z

/-- Proof: `Interval.Atlas.resolution`. -/
def claim_conjecture : Prop :=
  ¬ ∀ c : Nat, 0 < c → ∃ b : Nat, ∀ a, b ≤ a →
    (JournalSix.Wins a c .A (JournalSix.S a c) ↔ a%2 = 1 ∧ c%2 = 1)

/-- Proof: `CheckSix.exactStart`. -/
def claim_six_opening : Prop :=
  ∀ {a : Nat}, (a%2 = 1 ∧ 15 ≤ a) ∨ (a%2 = 0 ∧ 22 ≤ a) → ∀ x : Nat,
    JournalSix.opening a 6 x ↔ x = (if a%2 = 1 then 11*a-8 else 16*a-26)

/-- Proof: `CheckOddOffsets.raw`. -/
def claim_odd_offsets : Prop :=
  ∀ a c : Nat, c < a → c%2 = 1 →
    (a%2 = 1 ∨ 4*c ≤ a+3 ∨ (11 ≤ c ∧ 4*c ≤ a+4)) →
    (JournalSix.Wins a c .A (JournalSix.S a c) ↔ a%2 = 1) ∧
    (JournalSix.Wins a c .B (JournalSix.S a c) ↔ a%2 = 0) ∧
    (∀ x, (0 < x ∧ Physical.Sum a c x ∧
      Physical.Lost a c (Physical.take a c (Physical.Board a c) x)) ↔
      a%2 = 1 ∧ a ≤ x ∧ x+c ≤ 2*a ∧ x%2 = 1)

/-- Proof: `CheckMenu.raw`. -/
def claim_common_list : Prop :=
  ∀ a C b : Nat, 10 ≤ C → C%2 = 0 → 4*C ≤ a+3 →
    ((∃ xs : List Nat, xs.length ≤ b ∧ ∀ c : Nat, 0 < c → c ≤ C →
        JournalSix.Wins a c .A (JournalSix.S a c) →
        ∃ x, x ∈ xs ∧ JournalSix.opening a c x) ↔
      if a%2 = 0 then C ≤ 2*b+4 else 2 ≤ b ∧ C ≤ 8*2^(b-2))

/-- Proof: `CheckMenu.four`. -/
def claim_common_list_example : Prop :=
  ∀ c : Nat, 0 < c → c ≤ 20 → JournalSix.Wins 77 c .A (JournalSix.S 77 c) →
    ∃ x, x ∈ [77, 839, 1133, 1117] ∧ JournalSix.opening 77 c x

/-- Proof: `CheckMenu.examples`. -/
def claim_common_list_minima : Prop :=
  (∀ xs : List Nat, xs.length ≤ 3 → ¬ ∀ c, 0 < c → c ≤ 20 →
    JournalSix.Wins 77 c .A (JournalSix.S 77 c) →
    ∃ x, x ∈ xs ∧ JournalSix.opening 77 c x) ∧
  (∀ xs : List Nat, xs.length ≤ 7 → ¬ ∀ c, 0 < c → c ≤ 20 →
    JournalSix.Wins 78 c .A (JournalSix.S 78 c) →
    ∃ x, x ∈ xs ∧ JournalSix.opening 78 c x)

/-- Proof: `CheckBlind.raw`. -/
def claim_fixed_opening : Prop :=
  ∀ a c x : Nat, 0 < c → c < a →
    ((0 < x ∧ ∃ parts : List Nat, parts.sum = x ∧ ∀ g ∈ parts, a ≤ g ∧ g ≤ 2*a - c) ∧
      (∃ f : Nat → Nat, CheckBlind.Always a c f
        (Physical.take a c (Physical.Board a c) x)) ↔
      a%2 = 1 ∧ c%2 = 1 ∧ a ≤ x ∧ x+c ≤ 2*a ∧ x%2 = 1)

/-- Proof: `CheckBlind.second`. -/
def claim_fixed_initial : Prop :=
  ∀ {a c : Nat}, 0 < c → c < a →
    ((∃ f, CheckBlind.Always a c f (Physical.Board a c)) ↔ a%2 = 0 ∧ c = 1)

/-- Proof: `CheckBlind.ray`. -/
def claim_fixed_ray : Prop :=
  ∀ {a c : Nat}, 0 < c → c < a →
    ((∃ f, CheckBlind.Always a c f (fun _ => True)) ↔ a%2 = 0 ∧ (c = 1 ∨ c%2 = 0))

/-- Proof: `CheckBlind.plays`. -/
def claim_fixed_strategy : Prop :=
  ∀ {a c : Nat} {P : Nat → Prop} {f : Nat → Nat},
    CheckBlind.Always a c f P → Physical.Lost a c P

/-- Proof: `CheckBlind.bridge`. -/
def claim_fixed_cut : Prop :=
  ∀ {a c : Nat} {P : Nat → Prop} {f : Nat → Nat}, c < a →
    (CheckBlind.Always a c f P ↔ Fixed.React a c f P)

/-- Proof: `CheckBlind.involution`. -/
def claim_fixed_inverse : Prop :=
  ∀ {a c : Nat} {P : Nat → Prop} {f : Nat → Nat}, c < a →
    CheckBlind.Always a c f P → ∀ x, P x → f (f x) = x

/-- Proof: `Fixed.React.fixed`. -/
def claim_fixed_pairing : Prop :=
  ∀ {a c : Nat} {P : Nat → Prop} {f : Nat → Nat},
    Fixed.React a c f P → Fixed.Fixed a c P f

/-- Proof: `Fixed.Fixed.bottom`. -/
def claim_fixed_minimal : Prop :=
  ∀ {P : Nat → Prop} {a c : Nat} {f : Nat → Nat},
    Fixed.Fixed a c P f → Fixed.Fixed a c (Fixed.floor a c P) f

/-- Proof: `Fixed.Fixed.minus`. -/
def claim_fixed_deletion : Prop :=
  ∀ {P Q : Nat → Prop} {a c : Nat} {f : Nat → Nat},
    Fixed.Fixed a c P f → Fixed.Matching Q f →
    Fixed.Fixed a c (fun x => P x ∧ ¬ Q x) f

/-- Proof: `PosetReplies.fixed_pairs`. -/
def claim_order_pairs : Prop :=
  ∀ {α : Type} {L : α → α → Prop} {B : α → Prop} {f : α → α},
    PosetReplies.Order L →
    WellFounded (fun x y => B x ∧ B y ∧ L x y ∧ x ≠ y) →
    PosetReplies.Wins L f B →
    (∀ x, B x → B (f x) ∧ f (f x) = x ∧ ¬ L x (f x) ∧ ¬ L (f x) x) ∧
    (∀ n x, PosetReplies.layer L B n x → PosetReplies.layer L B n (f x))

/-- Proof: `PosetReplies.minimal_layers`. -/
def claim_order_layers : Prop :=
  ∀ {α : Type} {L : α → α → Prop} {B : α → Prop} {f : α → α},
    PosetReplies.Order L →
    WellFounded (fun x y => B x ∧ B y ∧ L x y ∧ x ≠ y) →
    PosetReplies.Wins L f B →
    ∀ {C : α → Prop}, PosetReplies.Remaining L B C →
      (∀ x, C x → C (f x)) ∧
      (∀ x, PosetReplies.Minimal L C x → PosetReplies.Minimal L C (f x))

/-- Proof: `PosetReplies.two_rounds`. -/
def claim_order_two_rounds : Prop :=
  ∀ {α : Type} {L : α → α → Prop} {B : α → Prop} {f : α → α},
    Acc (fun D P => ∃ x, P x ∧ D = (fun y => P y ∧ ¬ L x y)) B →
    (PosetReplies.Wins L f B ↔
      (∀ x, B x → B (f x) ∧ ¬ L x (f x)) ∧
      ∀ x, B x → ∀ y, ((B y ∧ ¬ L x y) ∧ ¬ L (f x) y) →
        ((B (f y) ∧ ¬ L x (f y)) ∧ ¬ L (f x) (f y)) ∧ ¬ L y (f y))

/-- Proof: `IntervalReplies.strategy`. -/
def claim_response_tree : Prop :=
  ∀ {a c : Nat} {B : Nat → Prop} {f : Nat → Nat}, c < a →
    (CheckBlind.Always a c f B ↔ PosetReplies.Wins (Fixed.Hit a c) f B)

/-- Proof: `IntervalReplies.terminates`. -/
def claim_response_termination : Prop :=
  ∀ {a c : Nat}, c < a → ∀ B : Nat → Prop, Acc (PosetReplies.Step (Fixed.Hit a c)) B

/-- Proof: `IntervalReplies.two_moves`. -/
def claim_response_rounds : Prop :=
  ∀ {a c : Nat} {B : Nat → Prop} {f : Nat → Nat}, c < a →
    (CheckBlind.Always a c f B ↔
      (∀ x, B x → Physical.take a c B x (f x)) ∧
      ∀ x, B x → ∀ y, Physical.take a c (Physical.take a c B x) (f x) y →
        Physical.take a c (Physical.take a c (Physical.take a c B x) (f x)) y (f y))

/-- Proof: `IntervalReplies.pairs`. -/
def claim_response_layers : Prop :=
  ∀ {a c : Nat} {B : Nat → Prop} {f : Nat → Nat}, c < a →
    CheckBlind.Always a c f B →
    (∀ x, B x → B (f x) ∧ f (f x) = x ∧ ¬ Fixed.Hit a c x (f x) ∧ ¬ Fixed.Hit a c (f x) x) ∧
    (∀ {C : Nat → Prop}, PosetReplies.Remaining (Fixed.Hit a c) B C →
      ∀ x, PosetReplies.Minimal (Fixed.Hit a c) C x → PosetReplies.Minimal (Fixed.Hit a c) C (f x))

/-- Proof: `Interval.physicalOpen`. -/
def claim_reduced_openings : Prop :=
  ∀ {a c x : Nat}, 0 < c ∧ c < a ∧ 2*c ≤ a+1 →
    (JournalSix.opening a c x ↔ Interval.goodAt a c Interval.off (Physical.Board a c) x)

/-- Proof: `CheckTail.transfer`. -/
def claim_positive_loss : Prop :=
  ∀ {a c : Nat}, Interval.Region a c → ∀ P : Nat → Prop,
    Physical.Lost a c P ↔ Interval.Loss a c Interval.off P

/-- Proof: `Interval.recursion`. -/
def claim_exit_recurrence : Prop :=
  ∀ {a c : Nat} {P : Interval.Board} {J : Interval.Mark},
    Interval.Loss a c J P ↔ ¬ J P ∧ ¬ ∃ x, P x ∧ Interval.Loss a c J (Interval.cut a c P x)

/-- Proof: `Interval.Gate.equiv`. -/
def claim_finite_projection : Prop :=
  ∀ {a c b : Nat} {P U : Interval.Board} {I J K : Interval.Mark},
    Interval.Gate a c J b U K I → I P → (∃ n, ∀ x, P x → x < n) →
    (Interval.Loss a c J P ↔ Interval.Loss a c K (Interval.slide b U P))

/-- Proof: `Interval.Gate.moves`. -/
def claim_opening_projection : Prop :=
  ∀ {a c b x : Nat} {P U : Interval.Board} {I J K : Interval.Mark},
    Interval.Gate a c J b U K I → I P → ¬ K (Interval.slide b U P) →
    (Interval.goodAt a c J P x ↔
      ∃ i, x = b+i ∧ Interval.goodAt a c K (Interval.slide b U P) i)

/-- Proof: `Interval.Local.gate`. -/
def claim_strip_removal : Prop :=
  ∀ {a c b : Nat} {U P : Interval.Board} {J K : Interval.Mark},
    Interval.Local a c J P b U K → (∀ i, a ≤ i → U i) →
    Interval.Gate a c J b U K (Interval.Frozen a c P b U)

/-- Proof: `Interval.Local.openings`. -/
def claim_strip_openings : Prop :=
  ∀ {a c b : Nat} {U P : Interval.Board} {J K : Interval.Mark},
    Interval.Local a c J P b U K → (∀ i, a ≤ i → U i) →
    (∀ i, U i → P (b+i)) → ¬ K U → ∀ x,
    Interval.goodAt a c J P x ↔ ∃ i, x = b+i ∧ Interval.goodAt a c K U i

/-- Proof: `Interval.doubleSilence`. -/
def claim_double_cut : Prop :=
  ∀ {a c b : Nat}, Interval.Region a c → ∀ {t : Nat}, 2*a ≤ b → 0 < t →
    Interval.Silent a c (Physical.Board a c) b →
    Interval.Silent a c (fun _ => True) t → ∀ x, ¬ JournalSix.opening a c x

/-- Proof: `CheckGrowing.stages`. -/
def claim_odd_stages : Prop :=
  ∀ {a c : Nat}, Rim.Size a c → Rim.Stages a c

/-- Proof: `Rim.transfer`. -/
def claim_odd_translation : Prop :=
  ∀ {a c : Nat}, Rim.Size a c → Rim.Stages a c → ∀ x,
    JournalSix.opening a c x ↔ ∃ t, x+2*c+5 = 15*a+t ∧
      Interval.goodAt a c (Rim.mark a c) (Rim.initial a c) t

/-- Proof: `Rim.Path.special`. -/
def claim_special_pair : Prop :=
  ∀ {a c t : Nat} {P : Interval.Board}, Rim.Start a c t → Rim.Path a c t P →
    Rim.Good a c (Interval.duo a c P 1 (2*a))

/-- Proof: `Rim.Path.anchor`. -/
def claim_boundary_pair : Prop :=
  ∀ {a c t x y : Nat} {P : Interval.Board}, Rim.Start a c t → Rim.Path a c t P →
    c ≤ x → x < a+4-2*c → Rim.rim a y → (y = a ∨ c+1 ≤ x) →
    Rim.Good a c (Interval.duo a c P x y)

/-- Proof: `EdgePass.proved`. -/
def claim_odd_exclusions : Prop :=
  ∀ {a c : Nat}, Rim.Size a c → Rim.boundary a c

/-- Proof: `CheckEven.tests`. -/
def claim_even_tests : Prop :=
  ∀ {a c : Nat}, EvenCut.Size a c → EvenCut.Guards a c ∧ EvenCut.Tests a c

/-- Proof: `CheckEven.exactTwo`. -/
def claim_even_openings : Prop :=
  ∀ {a c : Nat}, EvenCut.Size a c → ∀ x,
    JournalSix.opening a c x ↔ x+4*c+1 = 15*a ∨ x+4*c+2 = 16*a

/-- Proof: `CheckGrowing.enumerate`. -/
def claim_odd_length : Prop :=
  ∀ {a c : Nat}, Rim.Size a c →
    (CheckGrowing.moves a c).length = c/2-1 ∧ (CheckGrowing.moves a c).Nodup ∧
    (∀ x, Physical.start a c x ↔ x ∈ CheckGrowing.moves a c)

/-- Proof: `CheckStrand.enumerate`. -/
def claim_preceding_length : Prop :=
  ∀ {a c : Nat}, Interval.Strand.Size a c →
    (CheckStrand.moves a c).length = c/2-2 ∧ (CheckStrand.moves a c).Nodup ∧
    (∀ x, Physical.start a c x ↔ x ∈ CheckStrand.moves a c)

/-- Proof: `CheckStrand.endpoints`. -/
def claim_preceding_endpoints : Prop :=
  ∀ {a c : Nat}, Interval.Strand.Size a c →
    (Physical.start a c (12*a-c) ∧ Physical.start a c (12*a-6)) ∧
    (¬ Physical.start a c (15*a-2*c-2) ∧ ¬ Physical.start a c (15*a-c-6))

/-- Proof: `CheckGame.correct`. -/
def claim_finite_certificate : Prop :=
  ∀ {T : CheckGame.Tree} {x : Nat} {g : CheckGame.Game} {P : Nat → Prop},
    CheckGame.verified g T = true →
    (∀ z, CheckGame.Known T z → (P z ↔ ¬ g.mark z ∧ ∀ y ∈ g.children z, ¬ P y)) →
    CheckGame.Known T x → (P x ↔ CheckGame.label T x = 1)

/-- Proof: `CheckRayLengths.raw`. -/
def claim_interval_lengths : Prop :=
  ∀ a c : Nat, 4 ≤ c → 2*c+1 ≤ a → a%2 = 1 → c%2 = 0 →
    ∀ b r L : Nat, r = a-(c-1) → L = 2*a+r →
    (∀ n, Physical.Lost a c (fun j => b ≤ j ∧ j < b+n) ↔ n%L < a ∧ n%L%2 = 0) ∧
    (∀ p, (∀ n, Physical.Lost a c (fun j => b ≤ j ∧ j < b+(p+n)) ↔
      Physical.Lost a c (fun j => b ≤ j ∧ j < b+n)) ↔ L ∣ p) ∧
    (∀ p, (∀ Q : Nat → Prop, (∀ j, j < p → Q j) →
      (∀ j, Q j → ∀ i, i ≤ j → Physical.Sum a c (j-i) → Q i) →
      ∀ i, i < p → ∃ y, Physical.take a c Q i y ∧
        Physical.Lost a c (Physical.take a c (Physical.take a c Q i) y)) ↔ L ∣ p) ∧
    (∀ n t x : Nat, t = n%L →
      ((b ≤ x ∧ x < b+n ∧ Physical.Lost a c
        (Physical.take a c (fun j => b ≤ j ∧ j < b+n) x)) ↔
       ∃ i, x = b+(n-t+i) ∧
         ((t < a ∧ i < t ∧ t%2 = 1) ∨
          (a ≤ t ∧ t < 2*a ∧ i < a ∧ min (t-a) i%2 = 0 ∧
            (t-a-(r+i))%2 = 0 ∧ (i ≤ r ∨ t-a ≤ r)) ∨
          (2*a ≤ t ∧ (((c-1 < i ∧ i ≤ r ∧ i%2 = 0) ∧
            (t-2*a ≤ i-(c-1) ∨ ((t-2*a)%2 = 1 ∧ t-2*a < i))) ∨
            (i = 2*a ∧ r-(c-1) < t-2*a ∧ (t-2*a)%2 = 0))))))

/-- Proof: `Physical.move`. -/
def claim_positive_move : Prop :=
  ∀ {a c x : Nat} {P : Nat → Prop}, c < a →
    Physical.positive (JournalSix.remaining a c P x) =
      Physical.take a c (Physical.positive P) x

/-- Proof: `Physical.loses`. -/
def claim_positive_loss_tree : Prop :=
  ∀ {a c : Nat} {P : Nat → Prop}, c < a → P 0 →
    (JournalSix.Wins a c .B P ↔ Physical.Lost a c (fun y => 0 < y ∧ P y))

/-- Proof: `Interval.Atlas.complete`. -/
def claim_poisoned_classification : Prop :=
  ∀ a c : Nat, 0 < c → c < a → 4*c ≤ a+3 →
    ∀ x, JournalSix.opening a c x ↔ Interval.forecast a c x

/-- Proof: `Interval.Atlas.extremal`. -/
def claim_attained_bounds : Prop :=
  Interval.classification → ∀ a : Nat,
    0 < Interval.Atlas.firstCap a ∨ 0 < Interval.Atlas.lastCap a →
    ∃ c, 0 < c ∧ c < a ∧ 4*c ≤ a+3 ∧
      JournalSix.opening a c (Interval.Atlas.firstCap a) ∧
      JournalSix.opening a c (Interval.Atlas.lastCap a) ∧
      ∀ x, JournalSix.opening a c x → Interval.Atlas.firstCap a ≤ x

/-- Proof: `Interval.tiny123`. -/
def claim_first_offsets : Prop :=
  ∀ a c : Nat, 0 < c → c < a → 4*c ≤ a+3 → c ≤ 3 →
    ∀ x, JournalSix.opening a c x ↔ Interval.forecast a c x

/-- Proof: `Interval.Tiny.noTop`. -/
def claim_maximum : Prop :=
  ∀ {a x : Nat} {P : Interval.Board}, P x → (∀ y, P y → Interval.D a 2 y x) →
    ¬ Interval.Loss a 2 Interval.off P

/-- Proof: `Interval.Tiny.two`. -/
def claim_two_no_opening : Prop :=
  ∀ {a : Nat}, 2 < a → ∀ x, ¬ JournalSix.opening a 2 x

/-- Proof: `Interval.Tiny.three`. -/
def claim_three_no_opening : Prop :=
  ∀ {a : Nat}, 10 ≤ a → a%2 = 0 → ∀ x, ¬ JournalSix.opening a 3 x

/-- Proof: `Interval.Rotor.FourOdd.lower`. -/
def claim_four_odd_cut : Prop :=
  ∀ {a : Nat}, 13 ≤ a → a%2 = 1 →
    Interval.Silent a 4 (Physical.Board a 4) (8*a-4)

/-- Proof: `Interval.Rotor.FourEven.lower`. -/
def claim_four_even_cut : Prop :=
  ∀ {a : Nat}, 14 ≤ a → a%2 = 0 →
    Interval.Silent a 4 (Physical.Board a 4) (10*a-11)

/-- Proof: `Interval.fiveCuts`. -/
def claim_five_cuts : Prop :=
  ∀ a : Nat, 18 ≤ a → a%2 = 0 →
    Interval.Silent a 5 (Physical.Board a 5) (7*a+3) ∧
    Interval.Silent a 5 (Physical.Board a 5) (9*a+4)

/-- Proof: `Interval.sevenCut`. -/
def claim_seven_cut : Prop :=
  ∀ a : Nat, 26 ≤ a → a%2 = 0 →
    Interval.Silent a 7 (Physical.Board a 7) (7*a+7)

/-- Proof: `Interval.nineCut`. -/
def claim_nine_cut : Prop :=
  ∀ a : Nat, 34 ≤ a → a%2 = 0 →
    Interval.Silent a 9 (Physical.Board a 9) (7*a+11)

/-- Proof: `CheckCoast.shield`. -/
def claim_larger_odd_cut : Prop :=
  ∀ {a c : Nat}, 11 ≤ c → 4*c ≤ a+4 → a%2 = 0 → c%2 = 1 →
    Interval.Silent a c (Physical.Board a c) (7*a+2*c-7)

/-- Proof: `Interval.Eight.silence`. -/
def claim_eight_cut : Prop :=
  ∀ {a : Nat}, 31 ≤ a → a%2 = 1 →
    Interval.Silent a 8 (Physical.Board a 8) (20*a-21)

/-- Proof: `Eight29.cut639`. -/
def claim_eight_at_twenty_nine : Prop :=
  Interval.Silent 29 8 (Physical.Board 29 8) 639

/-- Proof: `Twenty.silent`. -/
def claim_six_boundary_cut : Prop :=
  Interval.Silent 20 6 (Physical.Board 20 6) 249

/-- Proof: `EvenG.LastFront.Reef.cutAt`. -/
def claim_larger_even_boundary_cut : Prop :=
  ∀ {a c : Nat}, 8 ≤ c → c%2 = 0 → a+4 = 4*c →
    Interval.Silent a c (Physical.Board a c) (13*a+1-2*c)

/-- Proof: `EvenG.LastFront.Reef.loses`. -/
def claim_larger_even_boundary_loss : Prop :=
  ∀ {a c : Nat}, 8 ≤ c → c%2 = 0 → a+4 = 4*c →
    JournalSix.Wins a c .B (JournalSix.S a c) ∧ ¬ ∃ x, Physical.start a c x

/-- Proof: `Blocks.advance`. -/
def claim_ray_translation : Prop :=
  ∀ {a c b d : Nat} {P : Interval.Board}, Interval.Silent a c P b → (∀ i, P (b+i)) →
    (Interval.Silent a c P (b+d) ↔ Interval.Silent a c (fun _ => True) d)

/-- Proof: `Layers.consecutive`. -/
def claim_odd_ray_cut : Prop :=
  ∀ a c : Nat, 7 ≤ c → 3*(c-1) ≤ a → a%2 = 0 → c%2 = 1 →
    Interval.Silent a c (fun _ => True) (2*a+c-4)

/-- Proof: `Layers.Ray.evenTail`. -/
def claim_even_ray_cut : Prop :=
  ∀ {a c : Nat}, 4 ≤ c → 2*c+1 ≤ a → a%2 = 1 → c%2 = 0 →
    Interval.Silent a c (fun _ => True) (3*a-(c-1))

/-- Proof: `Fixed.paired`. -/
def claim_ray_neighbours : Prop :=
  ∀ {a c : Nat}, 0 < c → c < a → a%2 = 0 → c = 1 ∨ c%2 = 0 →
    Fixed.Fixed a c (fun _ => True) (fun x => if x%2 = 0 then x+1 else x-1)

/-- Proof: `Interval.Rotor.square`. -/
def claim_column_base : Prop :=
  ∀ {F : Interval.Rotor.Form} {a j q : Nat}, Interval.Rotor.Fits F a → j < a →
    (Physical.Board a F.c (q*a+j) ↔ 1 ≤ q ∧ (q = 1 → j+F.c ≤ a))

/-- Proof: `Interval.Rotor.removal`. -/
def claim_column_cut : Prop :=
  ∀ {F : Interval.Rotor.Form} {a i j p q : Nat}, Interval.Rotor.Fits F a → i < a → j < a →
    (Interval.D a F.c (q*a+i) (p*a+j) ↔
      q + (if j = i then 0 else if j < i then (if i-j ≤ F.c-1 then 3 else 2)
           else (if a+i ≤ j+(F.c-1) then 2 else 1)) ≤ p)

/-- Proof: `Interval.Rotor.cap_le`. -/
def claim_column_range : Prop :=
  ∀ {F : Interval.Rotor.Form} {a i j : Nat}, Interval.Rotor.cap F a i j ≤ 3

/-- Proof: `Interval.Rotor.Represents.play`. -/
def claim_column_update : Prop :=
  ∀ {F : Interval.Rotor.Form} {a i q : Nat} {H : Nat → Nat} {P : Interval.Board},
    Interval.Rotor.Fits F a → Interval.Rotor.Represents F a P H → i < a →
    Interval.Rotor.Represents F a (Interval.cut a F.c P (q*a+i))
      (fun j => min (H j) (q + Interval.Rotor.cap F a i j))

/-- Proof: `Interval.Rotor.Good.play`. -/
def claim_column_minimum : Prop :=
  ∀ {F : Interval.Rotor.Form} {a k i q : Nat} {H : Nat → Nat},
    Interval.Rotor.Fits F a → Interval.Rotor.Good F a k H → 1 ≤ q → i < a →
    (q = 1 → i+F.c ≤ a) →
    Interval.Rotor.Good F a (min k q) (Interval.Rotor.clipped F a q i H)

/-- Proof: `Interval.Rotor.loss_iff`. -/
def claim_word_rule : Prop :=
  ∀ {F : Interval.Rotor.Form} {a k : Nat} {H : Nat → Nat} {P : Interval.Board}
    {L : Nat → (Nat → Nat) → Prop}, Interval.Rotor.Fits F a →
    Interval.Rotor.WordRule F a L → Interval.Rotor.Good F a k H →
    Interval.Rotor.Represents F a P H → (Interval.Loss a F.c Interval.off P ↔ L k H)

end RefereeStatement
