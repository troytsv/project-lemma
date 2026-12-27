import Density
import Nineteen
import BoardSpec
import Contacts
import Incidence
import Regression
import Compare
import Wrap
import Uniform
import Families
import Joint
import Starting
import FullSpec
import Expected
import CompareAll
import Adverse
import BoundaryPath
import CheckBoard

/-!
# Problem 037 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `Thin.open_bound`. -/
def claim_path_cover : Prop :=
  ∀ {r n m : ℕ}, 3 ≤ r → 0 < n → ExternalSpec.hasPath r n m → m ≤ 2 * (r + 1) * n

/-- Proof: `Thin.closed_bound`. -/
def claim_cycle_cover : Prop :=
  ∀ {r n m : ℕ}, 3 ≤ r → 0 < n → ExternalSpec.hasCycle r n m → m + 2 ≤ 2 * (r + 1) * n

/-- Proof: `Thin.exact_multiples`. -/
def claim_all_multiples : Prop :=
  ∀ {r n : ℕ}, 3 ≤ r → ∀ q : ℕ, 0 < q → n = (4 * r + 2) * q →
      (ExternalSpec.hasPath r n (2 * (r + 1) * n) ∧
        ∀ m : ℕ, ExternalSpec.hasPath r n m → m ≤ 2 * (r + 1) * n) ∧
      (ExternalSpec.hasCycle r n (2 * (r + 1) * n - 2) ∧
        ∀ m : ℕ, ExternalSpec.hasCycle r n m → m + 2 ≤ 2 * (r + 1) * n)

/-- Proof: `Thin.prescribed`. -/
def claim_central_jump : Prop :=
  ∀ {r n : ℕ}, 3 ≤ r → ∀ q : ℕ, 0 < q → n = (4 * r + 2) * q →
      ∀ x y : ExternalSpec.Cell r n, (r ≤ x.1.val ∧ x.1.val ≤ 2 * r) →
        (r ≤ y.1.val ∧ y.1.val ≤ 2 * r) → ExternalSpec.move x y →
        ∃ f : Fin (2 * (r + 1) * n) → ExternalSpec.Cell r n, ExternalSpec.IsPath f ∧
          ∃ i k : Fin (2 * (r + 1) * n), i.val + 1 = (r + 1) * n ∧
            k.val = i.val + 1 ∧ f i = x ∧ f k = y

/-- Proof: `Thin.densities`. -/
def claim_both_densities : Prop :=
  ∀ r : ℕ, 3 ≤ r →
      Filter.Tendsto (ExternalSpec.fraction ExternalSpec.hasPath r) Filter.atTop (nhds
    (ExternalSpec.target r)) ∧
      Filter.Tendsto (ExternalSpec.fraction ExternalSpec.hasCycle r) Filter.atTop (nhds
    (ExternalSpec.target r))

/-- Proof: `Thin.open_flip`. -/
def claim_path_axes : Prop :=
  ∀ {r h w m : ℕ}, ExternalSpec.trail r h w m ↔ ExternalSpec.trail r w h m

/-- Proof: `Thin.closed_flip`. -/
def claim_ring_axes : Prop :=
  ∀ {r h w m : ℕ}, ExternalSpec.circuit r h w m ↔ ExternalSpec.circuit r w h m

/-- Proof: `Thin.length_bounds`. -/
def claim_width_error : Prop :=
  ∀ {r n : ℕ}, 3 ≤ r → 4*r+2 ≤ n →
      ExternalSpec.hasPath r n (ExternalSpec.maxAt ExternalSpec.hasPath r n) ∧ ExternalSpec.hasCycle
    r n (ExternalSpec.maxAt ExternalSpec.hasCycle r n) ∧
      ExternalSpec.maxAt ExternalSpec.hasPath r n ≤ 2*(r+1)*n ∧ ExternalSpec.maxAt
    ExternalSpec.hasCycle r n + 2 ≤ 2*(r+1)*n ∧
      2*(r+1)*n ≤ ExternalSpec.maxAt ExternalSpec.hasPath r n + 2*(r+1)*(n%(4*r+2)) ∧
      2*(r+1)*n ≤ ExternalSpec.maxAt ExternalSpec.hasCycle r n + 2*(r+1)*(n%(4*r+2)) + 2

/-- Proof: `Thin.open_shape`. -/
def claim_path_equality : Prop :=
  ∀ {r n m : ℕ} {f : Fin m → ExternalSpec.Cell r n}, 3≤r → 0<n → ExternalSpec.IsPath f → m=2*(r+1)*n
    →
      (∀ z, ExternalSpec.marked r (ExternalSpec.xyz z) → ∃ i, f i=z) ∧
      (∀ i : Fin m, i.val=0 ∨ i.val+1=m → ¬ExternalSpec.marked r (ExternalSpec.xyz (f i))) ∧
      ∃ i : Fin m, i.val+1<m ∧ ∀ j, ExternalSpec.within f j ↔ j=i

/-- Proof: `Thin.closed_shape`. -/
def claim_cycle_equality : Prop :=
  ∀ {r n m : ℕ} {f : Fin m → ExternalSpec.Cell r n}, 3≤r → 0<n → ExternalSpec.IsPath f →
    ExternalSpec.closing f →
      m+2=2*(r+1)*n → (∀ z, ExternalSpec.marked r (ExternalSpec.xyz z) → ∃ i, f i=z) ∧
      ∃ i j : Fin m, i≠j ∧ ∀ k, ExternalSpec.within f k ↔ k=i ∨ k=j

/-- Proof: `Thin.split_lengths`. -/
def claim_path_pieces : Prop :=
  ∀ {r n m : ℕ} {f : Fin m → ExternalSpec.Cell r n}, 3≤r → 0<n → ExternalSpec.IsPath f → m=2*(r+1)*n
    →
      ∃ i : Fin m, i.val+1<m ∧ (∀ j, ExternalSpec.within f j ↔ j=i) ∧
      (∀ j, ExternalSpec.marked r (ExternalSpec.xyz (f j)) ↔
        ((j.val≤i.val ∧ j.val%2=1) ∨ (i.val<j.val ∧ j.val%2=0))) ∧
      i.val+1=ExternalSpec.piece r n (ExternalSpec.col r (ExternalSpec.xyz (f i))) ∧
      m-(i.val+1)=ExternalSpec.piece r n (ExternalSpec.col r (ExternalSpec.xyz (f (ExternalSpec.next
    i))))

/-- Proof: `Thin.extend`. -/
def claim_repeat_at_contacts : Prop :=
  ∀ {r n m t : ℕ} {c : Bool} {f : Fin m → ExternalSpec.Cell r n} {u v s z : ExternalSpec.Square},
      3≤r → ExternalSpec.IsPath f → (c=true → ExternalSpec.closing f) →
      ExternalSpec.contact r 0 u v → ExternalSpec.listed c f u v → ExternalSpec.contact r 1 s z →
    ExternalSpec.listed c f s z →
      ∀ q : ℕ, t=(4*r+2)*q →
      ∃ g : Fin (m+2*(r+1)*t) → ExternalSpec.Cell r (n+t), ExternalSpec.IsPath g ∧ (c=true →
    ExternalSpec.closing g) ∧
        ExternalSpec.subsequence c t f g ∧
        (∀ x, (∃ i, ExternalSpec.xyz (g i)=ExternalSpec.moved t x) ↔ (∃ i, ExternalSpec.xyz (f
    i)=x)) ∧
        (∀ x : ExternalSpec.Square, x.2<t → ExternalSpec.marked r x → ∃ i, ExternalSpec.xyz (g i)=x)
    ∧
        (∀ a b, ExternalSpec.listed c f a b → ¬ExternalSpec.pair u v a b → ¬ExternalSpec.pair s z a
    b →
          ExternalSpec.listed c g (ExternalSpec.moved t a) (ExternalSpec.moved t b)) ∧
        ExternalSpec.listed c g u v ∧ ExternalSpec.listed c g s z

/-- Proof: `Thin.from_seed`. -/
def claim_seed_transfer : Prop :=
  ∀ {r n t : ℕ}, 3≤r → r+1<n → ExternalSpec.eachFamily r n → ExternalSpec.closedInput r n →
      ∀ q : ℕ, t=(4*r+2)*q → ExternalSpec.solve r (n+t)

/-- Proof: `Thin.window`. -/
def claim_finite_window : Prop :=
  ∀ {r n : ℕ}, 3≤r →
      (∀ b, 4*r+2<b → b<8*r+4 → ExternalSpec.eachFamily r b ∧ ExternalSpec.closedInput r b) →
      4*r+2≤n → ExternalSpec.solve r n

/-- Proof: `Nineteen.seeds`. -/
def claim_odd_inputs : Prop :=
  ExternalSpec.eachFamily 4 19 ∧ ExternalSpec.closedInput 4 19

/-- Proof: `Nineteen.odd_width`. -/
def claim_odd_progression : Prop :=
  ∀ q : ℕ, ExternalSpec.solve 4 (19+18*q)

/-- Proof: `Thin.Trace.switch`. -/
def claim_switch : Prop :=
  ∀ {V : Type} {A B : Thin.Trace V} {a b c d : V},
    3≤A.n → 3≤B.n → A.Apart B → A.Edge a b → B.Edge c d →
    ∃ C, Thin.Trace.Swap A B C a b c d

/-- Proof: `Thin.Trace.weave`. -/
def claim_two_step : Prop :=
  ∀ {V : Type} {A B : Thin.Trace V} {a b c d e f g h : V},
    A.Apart B → (A.Edge a e ∧ A.Edge b e ∧ a≠b) → (B.Edge c f ∧ B.Edge d f ∧ c≠d) →
    (∀ x, x=g ∨ x=h → (A.Has x → x=e) ∧ (B.Has x → x=f)) →
    g≠h → ∃ C, Thin.Trace.Weave A B C a e b c f d g h

/-- Proof: `Thin.Trace.attach`. -/
def claim_splice_list : Prop :=
  ∀ {V : Type} {A B : Thin.Trace V} {c : Bool} {u v x y : V} {R : V → V → Prop},
    (∀ ⦃u v⦄, R u v → R v u) → (∀ ⦃z w⦄, A.Bond c z w → R z w) →
    (∀ ⦃z w⦄, B.Edge z w → R z w) → A.Apart B → A.Bond c u v → B.Edge x y →
    R u x → R v y → ∃ C, Thin.Trace.Added c R A B C u v x y

/-- Proof: `Thin.panel`. -/
def claim_all_layers : Prop :=
  ∀ {r a k : ℕ}, 3≤r → a<2 → k<r → ∃ C, Thin.Panel r a k C

/-- Proof: `Thin.Front.grow`. -/
def claim_one_family : Prop :=
  ∀ {r n a : ℕ} {P : Thin.Trace (ℕ × ℕ)}, Thin.Front r n a P → 3≤r → a<2 →
    ∀ q : ℕ, ∃ C, Thin.Front r (n+(4*r+2)*q) a C ∧ C.n=P.n+(r+1)*((4*r+2)*q)

/-- Proof: `ContactTest.add_path`. -/
def claim_open_contact : Prop :=
  ∃ g : Fin 233 → ExternalSpec.Cell 3 41, ExternalSpec.IsPath g ∧ g 0=(2,31) ∧ g 232=(3,28) ∧
    ExternalSpec.listed false g (3,0) (7,3) ∧ ExternalSpec.listed false g (6,0) (2,3)

/-- Proof: `ContactTest.add_cycle`. -/
def claim_wrap_contact : Prop :=
  ∃ g : Fin 238 → ExternalSpec.Cell 3 41, ExternalSpec.IsPath g ∧ ExternalSpec.closing g ∧
    ExternalSpec.listed true g (3,0) (7,3) ∧ ExternalSpec.listed true g (6,0) (2,3)

/-- Proof: `ContactTest.repeat_rejected`. -/
def claim_reject_repeat : Prop :=
  (∀ i j : Fin 15, j.val=i.val+1 → ExternalSpec.move (r:=3) (ContactTest.repeated i)
    (ContactTest.repeated j)) ∧
    ¬ ExternalSpec.IsPath (r:=3) ContactTest.repeated

/-- Proof: `Incidence.switch_iff`. -/
def claim_switch_iff : Prop :=
  ∀ {V : Type} (A B C : Thin.Trace V) (a b c d : V), Thin.Trace.Swap A B C a b c d ↔
    Incidence.switched A B C a b c d

/-- Proof: `Incidence.weave_iff`. -/
def claim_two_step_iff : Prop :=
  ∀ {V : Type} (A B C : Thin.Trace V) (a e b c f d g h : V), Thin.Trace.Weave A B C a e b c f d g h
    ↔ Incidence.reconnected A B C a e b c f d g h

/-- Proof: `Incidence.panel_iff`. -/
def claim_tile_iff : Prop :=
  ∀ (r a k : ℕ) (C : Thin.Trace (ℕ × ℕ)), Thin.Panel r a k C ↔ Incidence.boardTile r a k C

/-- Proof: `OddTest.opposite`. -/
def claim_two_orders : Prop :=
  (∃ f : Fin 190 → ExternalSpec.Cell 4 19, ExternalSpec.IsPath f ∧ f 93=(4,9) ∧ f 94=(8,4)) ∧
  (∃ g : Fin 190 → ExternalSpec.Cell 4 19, ExternalSpec.IsPath g ∧ g 95=(8,4) ∧ g 96=(4,9))

/-- Proof: `OddTest.failed_input`. -/
def claim_bad_cell : Prop :=
  Nineteen.firstIndex (Nineteen.first 0)=0 ∧ Nineteen.firstIndex (OddTest.changed 0)≠0 ∧
  ExternalSpec.IsPath (r:=4) Nineteen.first ∧ ¬ ExternalSpec.IsPath (r:=4) OddTest.changed

/-- Proof: `Thin.Plus.single`. -/
def claim_extra_column : Prop :=
  ∀ {r : ℕ}, 3≤r → ExternalSpec.eachFamily r (4*r+3) ∧ ExternalSpec.closedInput r (4*r+3)

/-- Proof: `Thin.Wide.arc`. -/
def claim_outer_window : Prop :=
  ∀ {r n : ℕ}, 3≤r → 4*r+4≤n → n<8*r+4 → ExternalSpec.eachFamily r n ∧ ExternalSpec.closedInput r n

/-- Proof: `Thin.complete_seeds`. -/
def claim_full_window : Prop :=
  ∀ {r n : ℕ}, 3≤r → 4*r+2<n → n<8*r+4 → ExternalSpec.eachFamily r n ∧ ExternalSpec.closedInput r n

/-- Proof: `Thin.all_wide`. -/
def claim_all_wide : Prop :=
  ∀ {r n : ℕ}, 3≤r → 4*r+2≤n → ExternalSpec.solve r n

/-- Proof: `Thin.wide_positions`. -/
def claim_jump_iff : Prop :=
  ∀ {r n : ℕ}, 3≤r → 4*r+2≤n → ∀ x y : ExternalSpec.Cell r n,
    ExternalSpec.marked r (ExternalSpec.xyz x) → ExternalSpec.marked r (ExternalSpec.xyz y) → ∀ k :
    ℕ,
    (∃ f : Fin (2*(r+1)*n) → ExternalSpec.Cell r n, ExternalSpec.IsPath f ∧
      ∃ i j, i.val+1=k ∧ j.val=k ∧ f i=x ∧ f j=y) ↔
    ((x.1.val=r ∧ y.1.val=2*r) ∨ (x.1.val=2*r ∧ y.1.val=r)) ∧
    ExternalSpec.gap x.2.val y.2.val (r+1) ∧ k=ExternalSpec.piece r n (ExternalSpec.col r
    (ExternalSpec.xyz x))

/-- Proof: `Compare.step`. -/
def claim_distance : Prop :=
  ∀ {r n : ℕ} {x y : Absolute.Cell r n}, Absolute.Adjacent x y ↔ ExternalSpec.move x y

/-- Proof: `Compare.wide`. -/
def claim_absolute : Prop :=
  ∀ r n : ℕ, 3≤r → 4*r+2≤n → Absolute.PathMaximum r n ∧ Absolute.CycleMaximum r n ∧
    Absolute.MiddlePositions r n

/-- Proof: `Compare.reversal`. -/
def claim_rounding : Prop :=
  Absolute.Occurs (r:=4) (n:=19) (4,0) (8,5) 96 ∧
    ¬ Absolute.Occurs (r:=4) (n:=19) (8,5) (4,0) 96 ∧
    Absolute.Occurs (r:=4) (n:=19) (8,5) (4,0) 94 ∧
    ¬ Absolute.Occurs (r:=4) (n:=19) (4,0) (8,5) 95

/-- Proof: `Wrap.close_test`. -/
def claim_closure : Prop :=
  (ExternalSpec.IsPath (r:=3) Wrap.good ∧ ExternalSpec.closing (r:=3) Wrap.good) ∧
    (ExternalSpec.IsPath (r:=3) Wrap.other ∧ ¬ ExternalSpec.closing (r:=3) Wrap.other) ∧
    Wrap.other 0=(3,2) ∧ Wrap.other 117=(6,14) ∧
    ExternalSpec.listed (r:=3) false Wrap.other (5,0) (1,3) ∧
    ExternalSpec.listed (r:=3) false Wrap.other (4,0) (8,3)

/-- Proof: `Thin.Trace.detour`. -/
def claim_edge_detour : Prop :=
  ∀ {V : Type} {A : Thin.Trace V} {u v b c : V},
    3≤A.n → Incidence.side A u v → ¬ Incidence.visit A b → ¬ Incidence.visit A c → b≠c →
    ∃ B, Thin.Trace.Detour A B u v b c

/-- Proof: `Thin.ordered_ring`. -/
def claim_trace_ring : Prop :=
  ∀ {V : Type} (D : V → Prop) (E : V → V → Prop),
    (∃ x, D x) →
    (∃ N : ℕ, ∀ f : ℕ → V, (∀ i, i<N → D (f i)) → ∃ i j, i<j ∧ j<N ∧ f i=f j) →
    (∀ ⦃x y⦄, E x y → E y x) → (∀ ⦃x y⦄, E x y → D x) → (∀ ⦃x⦄, ¬ E x x) →
    (∀ ⦃x⦄, D x → ∃ y z, y≠z ∧ ∀ u, E x u ↔ u=y ∨ u=z) →
    (∀ P : V → Prop, (∀ ⦃x y⦄, E x y → (P x ↔ P y)) → ∀ ⦃x y⦄, D x → D y → (P x ↔ P y)) →
    ∃ A : Thin.Trace V, 3≤A.n ∧ (∀ x, Incidence.visit A x ↔ D x) ∧
      (∀ x y, Incidence.side A x y ↔ E x y)

/-- Proof: `Thin.corridor`. -/
def claim_narrow_window : Prop :=
  ∀ {r n : ℕ}, 3≤r → 3*r+4≤n → n≤4*r+1 → ExternalSpec.eachFamily r n ∧ ExternalSpec.closedInput r n

/-- Proof: `Thin.rectangle`. -/
def claim_three_extra : Prop :=
  ∀ {r n : ℕ}, 3≤r → 3*r+4≤n → ExternalSpec.solve r n

/-- Proof: `Thin.rectangle_positions`. -/
def claim_middle_orders : Prop :=
  ∀ {r n : ℕ}, 3≤r → 3*r+4≤n → ∀ x y : ExternalSpec.Cell r n,
    ExternalSpec.marked r (ExternalSpec.xyz x) → ExternalSpec.marked r (ExternalSpec.xyz y) → ∀ k :
    ℕ,
    (∃ f : Fin (2*(r+1)*n) → ExternalSpec.Cell r n, ExternalSpec.IsPath f ∧
      ∃ i j, i.val+1=k ∧ j.val=k ∧ f i=x ∧ f j=y) ↔
    ((x.1.val=r ∧ y.1.val=2*r) ∨ (x.1.val=2*r ∧ y.1.val=r)) ∧
    ExternalSpec.gap x.2.val y.2.val (r+1) ∧ k=ExternalSpec.piece r n (ExternalSpec.col r
    (ExternalSpec.xyz x))

/-- Proof: `Thin.Cord.plus_one`. -/
def claim_plus_one : Prop :=
  ∀ {r n : ℕ}, 3≤r → n=3*r+2 → ExternalSpec.hasCycle r n (2*(r+1)*n-2)

/-- Proof: `Thin.Cord.plus_two`. -/
def claim_plus_two : Prop :=
  ∀ {r n : ℕ}, 3≤r → n=3*r+3 → ExternalSpec.hasCycle r n (2*(r+1)*n-2)

/-- Proof: `Thin.miss_one`. -/
def claim_miss_one : Prop :=
  ∀ {r n m : ℕ} {f : Fin m → ExternalSpec.Cell r n}, 3≤r → n=3*r+2 → ExternalSpec.IsPath f →
    m≤2*(r+1)*n-1

/-- Proof: `Thin.require_six`. -/
def claim_only_six : Prop :=
  ∀ {r n m : ℕ} {f : Fin m → ExternalSpec.Cell r n}, 3≤r → n=3*r+3 → ExternalSpec.IsPath f →
    m=2*(r+1)*n → r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=8 ∨ r=10

/-- Proof: `Thin.bonus`. -/
def claim_six_attain : Prop :=
  ∀ {r : ℕ}, (r=3 ∨ r=4 ∨ r=5 ∨ r=6 ∨ r=8 ∨ r=10) → ExternalSpec.hasPath r (3*r+3) (2*(r+1)*(3*r+3))

/-- Proof: `Thin.outer_required`. -/
def claim_outer_column : Prop :=
  ∀ {r n m : ℕ} {f : Fin m → ExternalSpec.Cell r n}, 3≤r → n=3*r+3 → r%2=0 →
      ExternalSpec.IsPath f → m=2*(r+1)*n → ∀ k : Fin m, ExternalSpec.within f k →
      ∃ i, (i=k ∨ i=ExternalSpec.next k) ∧ (f i).2.val%2=1 ∧
        ((f i).2.val≤r ∨ 2*r+2≤(f i).2.val)

/-- Proof: `Thin.cycle_gain_from`. -/
def claim_omitted_start : Prop :=
  ∀ {r n m : ℕ} {f : Fin m → ExternalSpec.Cell r n}, 3≤r → 3*r+1≤n → ExternalSpec.IsPath f →
    ExternalSpec.closing f →
      m+2=2*(r+1)*n → ∀ x : ExternalSpec.Cell r n, (∀ i, f i≠x) →
      ∃ g : Fin (m+1) → ExternalSpec.Cell r n, ExternalSpec.IsPath g ∧ g 0=x ∧
        ∀ v, (∃ j, g j=v) ↔ v=x ∨ ∃ i, f i=v

/-- Proof: `Thin.Crown.Layer.cost`. -/
def claim_paired_entries : Prop :=
  ∀ {h : Int} {A : (Bool × Bool) → Prop} {E : Thin.Crown.Graph}, Thin.Crown.Layer h A E → 1≤h →
    h≤2*Thin.Crown.count A

/-- Proof: `Thin.nonsquare`. -/
def claim_rectangles : Prop :=
  ∀ {r n : ℕ}, 3≤r → 3*r+1<n → ExternalSpec.tableAt r (3*r+1) n (ExternalSpec.nonsquarePath r n)
    (2*(r+1)*n-2)

/-- Proof: `Thin.full_width`. -/
def claim_pointwise : Prop :=
  ∀ {r n : ℕ}, 3≤r → 3*r+1≤n → (ExternalSpec.hasPath r n (2*(r+1)*n) ↔ ExternalSpec.cutoff r≤n)

/-- Proof: `Thin.cycle_threshold`. -/
def claim_pointwise_cycle : Prop :=
  ∀ {r n : ℕ}, 3≤r → 3*r+1≤n → (ExternalSpec.hasCycle r n (2*(r+1)*n-2) ↔ 3*r+2≤n)

/-- Proof: `Thin.eventual_full`. -/
def claim_all_following : Prop :=
  ∀ {r : ℕ}, 3≤r → ∀ {w : ℕ}, (∀ n, w≤n → ExternalSpec.hasPath r n (2*(r+1)*n)) ↔
    ExternalSpec.cutoff r≤w

/-- Proof: `Thin.eventual_cycle`. -/
def claim_all_following_cycle : Prop :=
  ∀ {r : ℕ}, 3≤r → ∀ {w : ℕ}, (∀ n, w≤n → ExternalSpec.hasCycle r n (2*(r+1)*n-2)) ↔ 3*r+2≤w

/-- Proof: `Thin.uniform`. -/
def claim_both_orientations : Prop :=
  ∀ {r n : ℕ}, 3≤r → 3*r+1≤n →
    ExternalSpec.tableAt r (3*r+1) n (Expected.pathAnswer r n) (Expected.cycleAnswer r n) ∧
    ExternalSpec.tableAt r n (3*r+1) (Expected.pathAnswer r n) (Expected.cycleAnswer r n)

/-- Proof: `Compare.all`. -/
def claim_absolute_table : Prop :=
  ∀ r n : ℕ, 3 ≤ r → 3*r+1 ≤ n →
   (∃ v : Fin (Expected.pathAnswer r n) → Absolute.Cell r n, Absolute.Path v) ∧
   (∀ (m : ℕ) (v : Fin m → Absolute.Cell r n), Absolute.Path v → m ≤ Expected.pathAnswer r n) ∧
   (∃ v : Fin (Expected.cycleAnswer r n) → Absolute.Cell r n, Absolute.Cycle v) ∧
   (∀ (m : ℕ) (v : Fin m → Absolute.Cell r n), Absolute.Cycle v → m ≤ Expected.cycleAnswer r n) ∧
   (3*r+4 ≤ n → Absolute.MiddlePositions r n)

/-- Proof: `Thin.starting_color`. -/
def claim_starting_colour : Prop :=
  ∀ {r n a : ℕ}, 3≤r → 3*r+1≤n → a<2 → ExternalSpec.largest (ExternalSpec.shadeStart r n a)
   (if n=3*r+1 ∧ r%2=0 ∧ a=0 then Expected.pathAnswer r n-1 else Expected.pathAnswer r n)

/-- Proof: `Thin.choose_start`. -/
def claim_two_colours : Prop :=
  ∀ {r n a : ℕ}, 3≤r → 3*r+1<n → a<2 → ExternalSpec.shadeStart r n a (2*(r+1)*n-1)

/-- Proof: `Thin.lengths`. -/
def claim_joint_counts : Prop :=
  ∀ {r n : ℕ}, 3≤r → 3*r+1≤n → ExternalSpec.maxAt ExternalSpec.hasPath r n=Expected.pathAnswer r n ∧
    ExternalSpec.maxAt ExternalSpec.hasCycle r n=Expected.cycleAnswer r n

/-- Proof: `Thin.uniform_bounds`. -/
def claim_uniform_error : Prop :=
  ∀ {r n : ℕ}, 3≤r → 3*r+1≤n →
   2*(r+1)*n ≤ ExternalSpec.maxAt ExternalSpec.hasCycle r n + (2*r+2) ∧
   ExternalSpec.maxAt ExternalSpec.hasCycle r n + 1 ≤ ExternalSpec.maxAt ExternalSpec.hasPath r n ∧
   ExternalSpec.maxAt ExternalSpec.hasPath r n ≤ 2*(r+1)*n

/-- Proof: `Thin.joint_estimate`. -/
def claim_mixed_estimate : Prop :=
  ∀ {r n : ℕ}, 3≤r → 3*r+1≤n → ∀ v : ℕ, (v=ExternalSpec.maxAt ExternalSpec.hasPath r n ∨
    v=ExternalSpec.maxAt ExternalSpec.hasCycle r n) →
   2*((3*r+1)*n) < 3*v ∧ 3*v ≤ 2*((3*r+1)*n)+4*n

/-- Proof: `Thin.pairwise_density`. -/
def claim_mixed_limit : Prop :=
  ∀ {u w f : ℕ → ℕ}, Filter.Tendsto u Filter.atTop Filter.atTop →
      (∀ᶠ i in Filter.atTop, 3*u i+1≤w i) →
      (∀ i, f i=ExternalSpec.maxAt ExternalSpec.hasPath (u i) (w i) ∨ f i=ExternalSpec.maxAt
    ExternalSpec.hasCycle (u i) (w i)) →
      Filter.Tendsto (fun i => (f i : ℝ)/↑((3*u i+1)*w i)) Filter.atTop (nhds (2/3))

/-- Proof: `Thin.Gem.exact_square`. -/
def claim_squares : Prop :=
  ∀ {r : ℕ}, 3≤r → ExternalSpec.tableAt r (3*r+1) (3*r+1)
   (if r%2=1 then 2*(r+1)*(3*r+1)-(r+1)+2 else 2*(r+1)*(3*r+1)-(2*r+2)+3)
   (if r%2=1 then 2*(r+1)*(3*r+1)-(r+1)+0 else 2*(r+1)*(3*r+1)-(2*r+2)+0)

/-- Proof: `Thin.Square.forced_ends`. -/
def claim_endpoints : Prop :=
  ∀ {r m : ℕ} {f : Fin m → ExternalSpec.board r}, 3≤r → ExternalSpec.IsPath f →
    m=Expected.pathAnswer r (3*r+1) →
      ∀ i : Fin m, i.val=0 ∨ i.val+1=m →
        ¬ExternalSpec.strip r (f i).1.val ∧ ¬ExternalSpec.strip r (f i).2.val ∧ (r%2=0 →
    ExternalSpec.toneOf (f i)=1)

/-- Proof: `CheckBoard.essential`. -/
def claim_occupied : Prop :=
  ∀ {r m : ℕ} {f : Fin m → Absolute.Cell r (3*r+1)} {c : Bool}, 3≤r → Absolute.Path f → (c=true →
    Absolute.Cycle f) →
   m=(if c then Expected.cycleAnswer r (3*r+1) else Expected.pathAnswer r (3*r+1)) →
   ∀ x : Absolute.Cell r (3*r+1), Absolute.Middle x ∨ (r≤x.2.val ∧ x.2.val≤2*r) →
   (r%2=0 → (x.1.val+x.2.val)%2=1) → ∃ i : Fin m, (c=true ∨ (i.val≠0 ∧ i.val+1<m)) ∧ f i=x

/-- Proof: `Thin.many_squares`. -/
def claim_many_sets : Prop :=
  ∀ {r : ℕ}, 3≤r →
      ExternalSpec.squareChoice r false (Expected.pathAnswer r (3*r+1)) ∧
      ExternalSpec.squareChoice r true (Expected.cycleAnswer r (3*r+1))

/-- Proof: `Thin.Square.start_even`. -/
def claim_even_start_loss : Prop :=
  ∀ {r : ℕ}, 3≤r → r%2=0 → ExternalSpec.largest (ExternalSpec.shadeStart r (3*r+1) 0)
    (Expected.pathAnswer r (3*r+1)-1)

/-- Proof: `Thin.Square.corner_diagonal`. -/
def claim_via_corner : Prop :=
  ∀ {r : ℕ} {u v w : ExternalSpec.board r}, 3≤r → ¬ExternalSpec.cover v → ExternalSpec.move u v →
    ExternalSpec.move v w → u≠w →
   (ExternalSpec.strip r u.1.val ∧ ExternalSpec.strip r u.2.val) ∧ (ExternalSpec.strip r w.1.val ∧
    ExternalSpec.strip r w.2.val) ∧
   ExternalSpec.gap u.1.val w.1.val 1 ∧ ExternalSpec.gap u.2.val w.2.val 1

/-- Proof: `Adverse.too_early`. -/
def claim_absolute_obstruction : Prop :=
  Absolute.PathMaximum 4 15 ∧ Absolute.Adjacent (r:=4) (n:=15) (4,0) (8,5) ∧
   ∀ k, ¬ Absolute.Occurs (r:=4) (n:=15) (4,0) (8,5) k

/-- Proof: `Adverse.next_two`. -/
def claim_next_widths : Prop :=
  Absolute.Occurs (r:=4) (n:=16) (4,0) (8,5) 80 ∧
   Absolute.Occurs (r:=4) (n:=17) (4,0) (8,5) 86 ∧
   Absolute.Occurs (r:=4) (n:=17) (8,5) (4,0) 84 ∧
   ¬Absolute.Occurs (r:=4) (n:=17) (4,0) (8,5) 84

/-- Proof: `Adverse.same_edges`. -/
def claim_changed_junction : Prop :=
  Absolute.Cycle (r:=3) Thin.Junction13.first ∧
   (∀ i, Absolute.Adjacent (Adverse.changed i) (Adverse.changed (ExternalSpec.next i))) ∧
   Thin.Junction13.firstIndex (Adverse.changed 4)=2 ∧ Adverse.changed 2=Adverse.changed 4 ∧
    ¬Absolute.Path Adverse.changed

/-- Proof: `Adverse.auxiliary`. -/
def claim_legal_switches : Prop :=
  (Adverse.via (4,7) (5,8) (1,11) ∧ Adverse.via (4,1) (5,0) (8,4) ∧
   Adverse.via (4,11) (5,12) (8,8) ∧ Adverse.via (4,5) (5,4) (1,1)) ∧
   (Adverse.via (5,7) (4,8) (8,11) ∧ Adverse.via (5,1) (4,0) (1,4) ∧
   Adverse.via (5,11) (4,12) (1,8) ∧ Adverse.via (5,5) (4,4) (8,1)) ∧
   ∀ p : Absolute.Cell 3 13,
   (Adverse.via (4,9) (5,10) p ↔ p=(8,6)) ∧ (Adverse.via (4,3) (5,2) p ↔ p=(8,6)) ∧
   (Adverse.via (5,9) (4,10) p ↔ p=(1,6)) ∧ (Adverse.via (5,3) (4,2) p ↔ p=(1,6))

/-- Proof: `BoundaryPath.two_paths`. -/
def claim_boundary_site : Prop :=
  Absolute.Path BoundaryPath.old ∧ Absolute.Path BoundaryPath.changed ∧
   BoundaryPath.old 0=(7,9) ∧ BoundaryPath.changed 0=(7,7) ∧
   BoundaryPath.old 30=(7,7) ∧ BoundaryPath.old 31=(4,3) ∧ BoundaryPath.changed 30=(0,0) ∧
    BoundaryPath.changed 31=(4,3) ∧
   BoundaryPath.old 21=(4,1) ∧ BoundaryPath.old 22=(1,5) ∧ BoundaryPath.old 25=(4,9) ∧
    BoundaryPath.old 26=(7,5) ∧
   BoundaryPath.changed 4=(7,5) ∧ BoundaryPath.changed 5=(4,9) ∧ BoundaryPath.changed 8=(1,5) ∧
    BoundaryPath.changed 9=(4,1)

/-- Proof: `Adverse.four`. -/
def claim_shared_corners : Prop :=
  Absolute.Cycle (Adverse.little (7,7)) ∧ Absolute.Path (Adverse.little (1,7)) ∧ ¬ Absolute.Cycle
    (Adverse.little (1,7))

/-- Proof: `CheckBoard.starts`. -/
def claim_colour_control : Prop :=
  ExternalSpec.shadeStart 4 13 1 123 ∧ ExternalSpec.shadeStart 4 13 0 122 ∧
   ¬ExternalSpec.shadeStart 4 13 0 123 ∧ ExternalSpec.shadeStart 4 14 0 139 ∧
    ExternalSpec.shadeStart 4 14 1 139 ∧
   ¬∃ f : Fin 123 → Absolute.Cell 4 13, Absolute.Path f ∧ f 0=(4,1)

/-- Proof: `CheckBoard.two_more`. -/
def claim_first_exclusion : Prop :=
  (∃ f : Fin 383 → Absolute.Cell 7 24, Absolute.Path f) ∧ (¬∃ f : Fin 384 → Absolute.Cell 7 24,
    Absolute.Path f) ∧
   (∃ f : Fin 486 → Absolute.Cell 8 27, Absolute.Path f) ∧ (¬∃ f : Fin 487 → Absolute.Cell 8 27,
    Absolute.Path f)

/-- Proof: `Thin.Square.match_unique`. -/
def claim_matched_pair : Prop :=
  ∀ {m : ℕ} {V : Type} {e : V → V → Prop} {f : Fin m → V},
   5≤m → (Function.Injective f ∧ ∀ i j : Fin m, j.val=i.val+1 → e (f i) (f j)) →
   ∀ {i j : Fin m} {x y : V}, Thin.Square.Matches f i x y → Thin.Square.Matches f j x y → i=j

/-- Proof: `Thin.Square.charge`. -/
def claim_bookkeeping : Prop :=
  ∀ {m : ℕ} {V : Type} {e : V → V → Prop} {f : Fin m → V} {c : Bool}
   {P : V → Prop} {S Q Y : Finset V} {b : V → V},
   5≤m → (Function.Injective f ∧ ∀ i j : Fin m, j.val=i.val+1 → e (f i) (f j)) →
   (c=true → 3≤m ∧ ∀ i j : Fin m, i.val+1=m → j.val=0 → e (f i) (f j)) →
   (∀ u v w, P v → e u v → e v w → u≠w →
     v∈S ∨ u∈Q ∨ w∈Q ∨ (u∈Y ∧ w=b u) ∨ (w∈Y ∧ u=b w)) →
   (Thin.Square.used c f P).card ≤ S.card+2*Q.card+Y.card ∧
   ((Thin.Square.used c f P).card = S.card+2*Q.card+Y.card →
     ∀ v∈S, ∃ i : Fin m, (c=true ∨ (i.val≠0 ∧ i.val+1<m)) ∧ f i=v)

end RefereeStatement
