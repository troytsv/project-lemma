import Reduction
import SevenBits

/-!
# Problem 034 · referee statements

These propositions state the exact contracts. Each comment identifies
the corresponding theorem in the proof sources under `formal/`.
This file declares propositions only. Imports may also contain proofs.

Model definitions are in the imports above.
-/

set_option warningAsError true

namespace RefereeStatement

/-- Proof: `Chomp.Loom.Cost.encoded_reduction`. -/
def claim_explicit_reduction : Prop :=
  ∃ t p, Chomp.Loom.Cost.Program (fun a : Chomp.Loom.Cost.Input => Chomp.Loom.instanceOf a.arena) t
    ∧ Chomp.Loom.Cost.Polynomial p ∧ ∀ a : Chomp.Loom.Cost.Input, (
    let w := Chomp.Loom.instanceOf a.arena;
    let S := Chomp.Loom.decodeTable w;
    let m := 80 * Chomp.Loom.unitSize a.vertices a.edges.length;
    Chomp.Loom.Cost.bill (fun g : Chomp.Loom.Cost.Input => Chomp.Loom.instanceOf g.arena) t a ≤ p
    (a.vertices + a.edges.length) ∧ Chomp.Numbers.Numerical S m ∧ m % 2 = 0 ∧ m < w.length ∧
    w.length < 2*m ∧ ¬S (w.length-1) ∧ (∀ y, w.length ≤ y → S y) ∧ ((∃ x, Chomp.Actual.starts S x) ↔
    a.arena.kayles a.vertices (fun i => i < a.vertices)) ∧ (Chomp.Actual.starts S m ↔ a.arena.kayles
    a.vertices (fun i => i < a.vertices)))

/-- Proof: `Chomp.Loom.number_chomp`. -/
def claim_number_chomp : Prop :=
  ∀ K : Chomp.Chain.Arena, (
    let w := Chomp.Loom.instanceOf K;
    let S := Chomp.Loom.decodeTable w;
    let m := 80 * Chomp.Loom.unitSize K.n K.m;
    Chomp.Numbers.Numerical S m ∧ m % 2 = 0 ∧ w.length = 134 * Chomp.Loom.unitSize K.n K.m ∧
    w.length ≤ 134 * Chomp.Loom.polynomial K.n K.m ∧ m < w.length ∧ w.length < 2*m ∧ ¬S (w.length-1)
    ∧ (∀ y, w.length ≤ y → S y) ∧ ((∃ x, Chomp.Actual.starts S x) ↔ K.kayles K.n (fun i => i < K.n))
    ∧ (Chomp.Actual.starts S m ↔ K.kayles K.n (fun i => i < K.n)))

/-- Proof: `Chomp.Loom.gap_reduction`. -/
def claim_even_gap_words : Prop :=
  ∀ (K : Chomp.Chain.Arena) (m : Nat), m % 2 = 0 → 80 * Chomp.Loom.unitSize K.n K.m ≤ m → (
    let w := Chomp.Loom.tableOf K m;
    let S := Chomp.Loom.decodeTable w;
    Chomp.Numbers.Numerical S m ∧ w.length = m + 54 * Chomp.Loom.unitSize K.n K.m ∧ m < w.length ∧
    w.length < 2*m ∧ ¬S (w.length-1) ∧ (∀ y, w.length ≤ y → S y) ∧ ((∃ x, Chomp.Actual.starts S x) ↔
    K.kayles K.n (fun i => i < K.n)) ∧ (Chomp.Actual.starts S m ↔ K.kayles K.n (fun i => i < K.n)))

/-- Proof: `Chomp.Seven.example_word`. -/
def claim_smallest_opening : Prop :=
  (
    let S := Chomp.Loom.decodeTable [false,true,true,true,false,false,true];
    Chomp.Numbers.Numerical S 4 ∧ ¬S 6 ∧ (∀ z, 7 ≤ z → S z) ∧ Chomp.Actual.starts S 5 ∧
    ¬Chomp.Actual.starts S 4)

/-- Proof: `Chomp.Match.sourceMove`. -/
def claim_source_move : Prop :=
  ∀ (K : Chomp.Chain.Arena) (k : Nat) (A : Chomp.Numbers.Pool), K.kayles (k+1) A ↔ ∃ i, i < K.n ∧ A
    i ∧ ¬K.kayles k (fun j => A j ∧ j ≠ i ∧ ¬∃ e, e < K.m ∧ ((i = K.vertex e false ∧ j = K.vertex e
    true) ∨ (j = K.vertex e false ∧ i = K.vertex e true)))

/-- Proof: `Chomp.Match.targetMove`. -/
def claim_target_move : Prop :=
  ∀ (S : Chomp.Numbers.Pool) (k : Nat) (l : List Nat), Chomp.Actual.can S (k+1) l ↔ ∃ y, 0 < y ∧ (S
    y ∧ ∀ u ∈ l, u ≤ y → ¬S (y-u)) ∧ ¬Chomp.Actual.can S k (y::l)

/-- Proof: `Chomp.Actual.horizon`. -/
def claim_finite_after_opening : Prop :=
  ∀ {S : Chomp.Numbers.Pool} {F m x k : Nat}, Chomp.Numbers.Numerical S m → Chomp.Series.Tail S F →
    x + F + 1 ≤ k → (¬Chomp.Actual.can S k [x] ↔ Chomp.Numbers.Losing S (Chomp.Numbers.apery S x))

/-- Proof: `Chomp.Actual.opening`. -/
def claim_opening_test : Prop :=
  ∀ {S : Chomp.Numbers.Pool} {F m : Nat}, Chomp.Numbers.Numerical S m → Chomp.Series.Tail S F → ∀ x,
    Chomp.Actual.starts S x ↔ Chomp.Series.Win S x

/-- Proof: `Chomp.Chain.Arena.convert`. -/
def claim_graph_to_coins : Prop :=
  ∀ K : Chomp.Chain.Arena, K.game.cold K.game.allVars ↔ ¬K.kayles K.n K.board

/-- Proof: `Chomp.Match.kayles`. -/
def claim_forced_switch : Prop :=
  ∀ {S C X : Chomp.Numbers.Pool} {N a : Nat} {v : Nat → Nat} {K : Chomp.Chain.Arena},
    Chomp.Match.Encodes S X C N a K.net v → Chomp.Box.num N C % 2 = 1 → a < N → (Chomp.Garden.cold S
    N X C ↔ K.kayles K.n K.board)

/-- Proof: `Chomp.Spikes.one_layer`. -/
def claim_common_row : Prop :=
  ∀ {S U : Chomp.Numbers.Pool} {m N x : Nat}, Chomp.Numbers.Numerical S m → Chomp.Fan.Down S U N →
    Chomp.Exchange.Atom S x → Chomp.Fan.Over S U x → Chomp.Spikes.Row S U → (Chomp.Numbers.Losing S
    U ↔ Chomp.Box.num N (Chomp.Fan.low S U) % 2 = 0 ∧ Chomp.Box.num N (Chomp.Spikes.High S U) % 2 =
    0)

/-- Proof: `Chomp.Circuit.fixes_all`. -/
def claim_auxiliary_replies : Prop :=
  ∀ (i : Nat), i ∈ Chomp.Circuit.tags → ∀ (r : Nat), r ∈ [0,1] → Chomp.Circuit.Reaches i r
    (Chomp.Circuit.reply i r)

/-- Proof: `Chomp.Circuit.walls`. -/
def claim_auxiliary_rows : Prop :=
  ∀ (R : List Nat), R ∈ Chomp.Circuit.ports → Chomp.Circuit.meets Chomp.Circuit.tags R →
    Chomp.Circuit.ok R

/-- Proof: `Chomp.Garden.Stand.step`. -/
def claim_touch_row : Prop :=
  ∀ {S U C D E F W : Chomp.Numbers.Pool} {m N p : Nat}, Chomp.Garden.Stand S U W C D E F N →
    Chomp.Garden.Pattern S W C D N → Chomp.Numbers.Numerical S m → Chomp.Fan.low S U p →
    Chomp.Garden.underTop S W p → (Chomp.Box.num N (Chomp.Fan.low S U) % 2 = 0 ∨ Chomp.Box.num N E %
    2 = 1 ∧ Chomp.Box.num N F % 2 = 1) → ¬Chomp.Numbers.Losing S (Chomp.Numbers.remove S U p)

/-- Proof: `Chomp.Garden.Stand.roof`. -/
def claim_touch_target : Prop :=
  ∀ {S U C D E F W : Chomp.Numbers.Pool} {m N x : Nat}, Chomp.Garden.Stand S U W C D E F N →
    Chomp.Garden.Pattern S W C D N → Chomp.Numbers.Numerical S m → W x → ¬Chomp.Numbers.Losing S
    (Chomp.Numbers.remove S U x)

/-- Proof: `Chomp.Garden.partly`. -/
def claim_one_group_even : Prop :=
  ∀ {S U C D E F W : Chomp.Numbers.Pool} {m N : Nat}, Chomp.Garden.Stand S U W C D E F N →
    Chomp.Numbers.Numerical S m → Chomp.Garden.Pattern S W C D N → (Chomp.Box.num N E % 2 = 0 ∨
    Chomp.Box.num N F % 2 = 0) → (Chomp.Numbers.Losing S U ↔ Chomp.Box.num N (Chomp.Fan.low S U) % 2
    = 0 ∧ Chomp.Box.num N E % 2 = 0 ∧ Chomp.Box.num N F % 2 = 0)

/-- Proof: `Chomp.Garden.Deck.start`. -/
def claim_board_to_parity : Prop :=
  ∀ {S V C D W : Chomp.Numbers.Pool} {m N : Nat} {X M : Chomp.Numbers.Pool} {f : Nat → Nat},
    Chomp.Garden.Deck S V W C D X M N f → Chomp.Numbers.Numerical S m → (Chomp.Numbers.Losing S V ↔
    Chomp.Garden.cold S N X C)

/-- Proof: `Chomp.Garden.Deck.one`. -/
def claim_isolated_reply : Prop :=
  ∀ {S V C D W : Chomp.Numbers.Pool} {m N i a : Nat} {X M : Chomp.Numbers.Pool} {f : Nat → Nat},
    Chomp.Garden.Deck S V W C D X M N f → Chomp.Numbers.Numerical S m → Chomp.Garden.Solo S X C N a
    → M i → Chomp.Fence.Spare S V i → ¬Chomp.Numbers.Losing S V → Chomp.Numbers.Losing S
    (Chomp.Numbers.remove S V i)

/-- Proof: `Chomp.Garden.Deck.bits`. -/
def claim_board_dichotomy : Prop :=
  ∀ {S V C D W : Chomp.Numbers.Pool} {m N a : Nat} {X M : Chomp.Numbers.Pool} {f : Nat → Nat},
    Chomp.Garden.Deck S V W C D X M N f → Chomp.Numbers.Numerical S m → Chomp.Garden.Gate S V X C M
    N a → (Chomp.Numbers.Losing S V ∨ ∃ (i : Nat), Chomp.Fence.Spare S V i ∧ Chomp.Numbers.Losing S
    (Chomp.Numbers.remove S V i))

/-- Proof: `Chomp.Fence.swap`. -/
def claim_arbitrary_isolate : Prop :=
  ∀ {S U : Chomp.Numbers.Pool} {m N p q : Nat}, Chomp.Numbers.Numerical S m → Chomp.Fan.Down S U N →
    Chomp.Fence.Spare S U p → Chomp.Fence.Spare S U q → Chomp.Numbers.Losing S (Chomp.Numbers.remove
    S U p) → Chomp.Numbers.Losing S (Chomp.Numbers.remove S U q)

/-- Proof: `Chomp.Fence.no_start`. -/
def claim_answer_high_openings : Prop :=
  ∀ {S : Chomp.Numbers.Pool} {m N : Nat}, Chomp.Fence.Rail S m N → Chomp.Fence.ShortReplies S N → ¬∃
    x, Chomp.Actual.starts S x

/-- Proof: `Chomp.Fence.Net.no_save`. -/
def claim_second_deletion : Prop :=
  ∀ {S : Chomp.Numbers.Pool} {m N x y : Nat} {D R : Bool → Chomp.Numbers.Pool}, Chomp.Fence.Net S m
    N D R → Chomp.Fence.trigger S m N x → Chomp.Spikes.High S (Chomp.Numbers.apery S x) y →
    Chomp.Fence.Tested S m (Chomp.Numbers.remove S (Chomp.Numbers.apery S x) y) →
    Chomp.Numbers.Losing S (Chomp.Numbers.remove S (Chomp.Numbers.apery S x) y)

/-- Proof: `Chomp.Fence.Net.short`. -/
def claim_short_replies : Prop :=
  ∀ {S : Chomp.Numbers.Pool} {m N : Nat} {D R : Bool → Chomp.Numbers.Pool}, Chomp.Fence.Net S m N D
    R → Chomp.Fence.Exposed S m N → Chomp.Fence.FirstBit S m → Chomp.Fence.ShortReplies S N

/-- Proof: `Chomp.Fence.Net.complete`. -/
def claim_all_openings_transfer : Prop :=
  ∀ {S : Chomp.Numbers.Pool} {m N : Nat} {D R : Bool → Chomp.Numbers.Pool}, Chomp.Fence.Net S m N D
    R → Chomp.Fence.Exposed S m N → (Chomp.Numbers.Losing S (Chomp.Numbers.apery S m) ∨
    Chomp.Fence.FirstBit S m) → ((∃ x, Chomp.Actual.starts S x) ↔ Chomp.Actual.starts S m)

/-- Proof: `Chomp.Screen.Guards.finish`. -/
def claim_composite_omissions : Prop :=
  ∀ {E W T G V : Chomp.Numbers.Pool} {J d : Nat} {P Y : Bool → Chomp.Numbers.Pool} {f idc : Nat →
    Nat} {L H : Nat → Nat → Int}, Chomp.Screen.Guards E T V L → Chomp.Band.Layout E W T J d →
    Chomp.Screen.Traces E T V H idc → Chomp.Screen.Markers E W G f → (∀ r, V r → G r) →
    Chomp.Screen.Parts E T G d P Y → Chomp.Band.Omission E W T G d P Y

/-- Proof: `Chomp.Repeat.robust`. -/
def claim_robust_rows : Prop :=
  ∀ {R A : Chomp.Numbers.Pool} {J h : Nat} {P : Bool → Chomp.Numbers.Pool}, Chomp.Repeat.palette R A
    J h P (Chomp.Box.num (54*J) (Chomp.Band.target R)) → Chomp.Band.RobustRows R (54*J) h P

/-- Proof: `Chomp.Loom.exactStep`. -/
def claim_scale_formula : Prop :=
  ∀ K : Chomp.Chain.Arena, Chomp.Loom.stepSize K = Chomp.Loom.unitSize K.n K.m

/-- Proof: `Chomp.Loom.parametric`. -/
def claim_positive_scale : Prop :=
  ∀ K : Chomp.Chain.Arena, 0 < Chomp.Loom.stepSize K

/-- Proof: `Chomp.Loom.width_exact`. -/
def claim_table_width : Prop :=
  ∀ (K : Chomp.Chain.Arena) (m : Nat), (Chomp.Loom.tableOf K m).length = m + 54*Chomp.Loom.stepSize
    K

/-- Proof: `Chomp.Loom.Bobbin.exists_names`. -/
def claim_distinct_name_existence : Prop :=
  ∀ N, Nonempty (Chomp.Loom.Names N)

/-- Proof: `Chomp.Loom.diagram_width`. -/
def claim_target_width : Prop :=
  ∀ Z : Chomp.Chain.Net, (Chomp.Loom.diagram Z).count ≤ (Z.n+2)^2

/-- Proof: `Chomp.Loom.Script.room`. -/
def claim_panel_room : Prop :=
  ∀ {Z : Chomp.Chain.Net} {D : Chomp.Loom.Grid Z} (S : Chomp.Loom.Script D), Chomp.Repeat.room
    (Chomp.Loom.Script.A S)

/-- Proof: `Chomp.Loom.Script.view`. -/
def claim_label_specification : Prop :=
  ∀ {Z : Chomp.Chain.Net} {D : Chomp.Loom.Grid Z} (S : Chomp.Loom.Script D), Chomp.Loom.Readout D
    (Chomp.Loom.scale D) (Chomp.Loom.Script.atCell S) (Chomp.Loom.Script.top S)

/-- Proof: `Chomp.Loom.Tine.missing`. -/
def claim_omitted_term : Prop :=
  ∀ {Z : Chomp.Chain.Net} {D : Chomp.Loom.Grid Z} {h : Chomp.Loom.Block} (S : Chomp.Loom.Script D),
    D.okay h → ¬Chomp.Loom.Script.W S (Chomp.Loom.Script.missing S h)

/-- Proof: `Chomp.Loom.Tine.layout`. -/
def claim_layout_assumptions : Prop :=
  ∀ {Z : Chomp.Chain.Net} {D : Chomp.Loom.Grid Z} (S : Chomp.Loom.Script D), Chomp.Band.Layout
    (Chomp.Loom.Script.E S) (Chomp.Loom.Script.W S) (Chomp.Loom.Script.T S) (Chomp.Loom.scale D)
    (Chomp.Loom.Script.edge S)

/-- Proof: `Chomp.Loom.Script.scales`. -/
def claim_five_widths : Prop :=
  ∀ {Z : Chomp.Chain.Net} {D : Chomp.Loom.Grid Z} (S : Chomp.Loom.Script D), Chomp.Repeat.scales
    (Chomp.Loom.scale D) (Chomp.Loom.Script.edge S) (Chomp.Loom.Script.E S) (Chomp.Loom.Script.W S)
    (Chomp.Loom.Script.T S) (D.wing (Chomp.Loom.Script.atCell S))

/-- Proof: `Chomp.Loom.Script.across`. -/
def claim_abstract_winners : Prop :=
  ∀ (K : Chomp.Chain.Arena) {D : Chomp.Loom.Grid K.net} (u : Chomp.Loom.Script D) (m : Nat), m%2=0 →
    78*Chomp.Loom.scale D+Chomp.Loom.Script.edge u≤m → ((∃ x, Chomp.Actual.starts
    (Chomp.Loom.Script.semigroup u m) x) ↔ K.kayles K.n K.board) ∧ (Chomp.Actual.starts
    (Chomp.Loom.Script.semigroup u m) m ↔ K.kayles K.n K.board)

/-- Proof: `Chomp.Loom.all_even`. -/
def claim_all_even_multiplicities : Prop :=
  ∀ (K : Chomp.Chain.Arena) (m : Nat), m%2=0 → 80*Chomp.Loom.stepSize K≤m → Chomp.Numbers.Numerical
    (Chomp.Loom.output K m) m ∧ m+54*Chomp.Loom.stepSize K<2*m ∧ ¬Chomp.Loom.output K m
    (m+54*Chomp.Loom.stepSize K-1) ∧ (∀ y, m+54*Chomp.Loom.stepSize K≤y → Chomp.Loom.output K m y) ∧
    ((∃ x, Chomp.Actual.starts (Chomp.Loom.output K m) x) ↔ K.kayles K.n K.board) ∧
    (Chomp.Actual.starts (Chomp.Loom.output K m) m ↔ K.kayles K.n K.board)

/-- Proof: `Chomp.Loom.exactShape`. -/
def claim_exact_shape : Prop :=
  ∀ (K : Chomp.Chain.Arena) (m : Nat), m%2=0 → 80*Chomp.Loom.stepSize K≤m → Chomp.Box.num (3*m)
    (Chomp.Exchange.Atom (Chomp.Loom.output K m)) + Chomp.Loom.amount K.n K.m=m ∧ m≤Chomp.Box.num
    (2*m) (Chomp.Exchange.PF (Chomp.Loom.output K m))+6*Chomp.Loom.stepSize K+1 ∧ Chomp.Box.num
    (2*m) (Chomp.Exchange.PF (Chomp.Loom.output K m))<m ∧ (∀ x, Chomp.Exchange.Atom
    (Chomp.Loom.output K m) x → x<3*m) ∧ ∀ x, Chomp.Exchange.PF (Chomp.Loom.output K m) x → x<2*m

/-- Proof: `Chomp.Loom.upper`. -/
def claim_polynomial_bound : Prop :=
  ∀ K : Chomp.Chain.Arena, Chomp.Loom.stepSize K≤Chomp.Loom.polynomial K.n K.m

/-- Proof: `Chomp.Loom.unrestricted`. -/
def claim_unrestricted_physical : Prop :=
  ∀ K : Chomp.Chain.Arena, (∃ x, 0<x ∧ Chomp.Loom.reduction K x ∧ ∃ l, ∀ k, l≤k → ¬Chomp.Actual.can
    (Chomp.Loom.reduction K) k [x]) ↔ K.kayles K.n (fun j => j<K.n)

/-- Proof: `Chomp.Loom.specified`. -/
def claim_prescribed_physical : Prop :=
  ∀ K : Chomp.Chain.Arena, Chomp.Actual.starts (Chomp.Loom.reduction K) (Chomp.Loom.multiplicity K)
    ↔ K.kayles K.n K.board

/-- Proof: `Chomp.Loom.bit_read`. -/
def claim_computed_bit : Prop :=
  ∀ (K : Chomp.Chain.Arena) (m x : Nat), (Chomp.Loom.chips K m).bit x=true ↔ Chomp.Loom.output K m x

/-- Proof: `Chomp.Loom.recovered`. -/
def claim_decoder : Prop :=
  ∀ (K : Chomp.Chain.Arena) (m : Nat), m%2=0 → 80*Chomp.Loom.stepSize K≤m → Chomp.Loom.decodeTable
    (Chomp.Loom.tableOf K m)=Chomp.Loom.output K m

/-- Proof: `Chomp.Loom.table_size`. -/
def claim_length : Prop :=
  ∀ K : Chomp.Chain.Arena, (Chomp.Loom.instanceOf K).length=134*Chomp.Loom.unitSize K.n K.m ∧
    (Chomp.Loom.instanceOf K).length≤134*Chomp.Loom.polynomial K.n K.m

/-- Proof: `Chomp.Loom.readback`. -/
def claim_canonical_decoding : Prop :=
  ∀ K : Chomp.Chain.Arena, Chomp.Loom.decodeTable (Chomp.Loom.instanceOf K)=Chomp.Loom.reduction K

/-- Proof: `Chomp.Loom.table_winner`. -/
def claim_literal_unrestricted : Prop :=
  ∀ K : Chomp.Chain.Arena, (∃ x, 0<x ∧ Chomp.Loom.decodeTable (Chomp.Loom.instanceOf K) x ∧ ∃ l, ∀
    n, l≤n → ¬Chomp.Actual.can (Chomp.Loom.decodeTable (Chomp.Loom.instanceOf K)) n [x]) ↔ K.kayles
    K.n (fun i => i<K.n)

/-- Proof: `Chomp.Loom.Cost.edge_list`. -/
def claim_edge_list : Prop :=
  ∀ (a : Chomp.Loom.Cost.Input) (i j : Nat), a.arena.adjacent i j ↔ (i,j) ∈ a.edges ∨ (j,i) ∈
    a.edges

/-- Proof: `Chomp.Loom.Cost.two_graphs`. -/
def claim_two_graphs : Prop :=
  (¬∃ x, Chomp.Actual.starts (Chomp.Loom.decodeTable (Chomp.Loom.instanceOf
    Chomp.Loom.Cost.emptyGraph.arena)) x) ∧ Chomp.Actual.starts (Chomp.Loom.decodeTable
    (Chomp.Loom.instanceOf Chomp.Loom.Cost.oneVertex.arena)) (80 * Chomp.Loom.unitSize 1 0)

/-- Proof: `Chomp.Loom.Cost.input_volume`. -/
def claim_cost_volume : Prop :=
  ∀ a : Chomp.Loom.Cost.Input, Chomp.Loom.Cost.Volume.vol a ≤ a.vertices +
    2*a.vertices*a.edges.length

/-- Proof: `Chomp.Loom.Cost.nameAt`. -/
def claim_cost_names : Prop :=
  ∀ {X : Type} [Chomp.Loom.Cost.Volume X] {n i : X → Nat}, Chomp.Loom.Cost.Fast n →
    Chomp.Loom.Cost.Fast i → Chomp.Loom.Cost.Fast (fun x => (Chomp.Loom.Bobbin.names (n x)).val (i
    x))

/-- Proof: `Chomp.Loom.Cost.cells`. -/
def claim_cost_cells : Prop :=
  ∀ {X : Type} [Chomp.Loom.Cost.Volume X] {a : X → Chomp.Loom.Cost.Input}, Chomp.Loom.Cost.Fast a →
    Chomp.Loom.Cost.Fast (fun x => (Chomp.Loom.Drum.register (Chomp.Loom.Glow.switches (a
    x).arena)).cells)

/-- Proof: `Chomp.Loom.Cost.blocks`. -/
def claim_cost_blocks : Prop :=
  ∀ {X : Type} [Chomp.Loom.Cost.Volume X] {a : X → Chomp.Loom.Cost.Input}, Chomp.Loom.Cost.Fast a →
    Chomp.Loom.Cost.Fast (fun x => (Chomp.Loom.Drum.register (Chomp.Loom.Glow.switches (a
    x).arena)).blocks)

/-- Proof: `Chomp.Loom.Cost.atCell`. -/
def claim_cost_address : Prop :=
  ∀ {X : Type} [Chomp.Loom.Cost.Volume X] {a : X → Chomp.Loom.Cost.Input} {c : X → Chomp.Loom.Cell},
    Chomp.Loom.Cost.Fast a → Chomp.Loom.Cost.Fast c → Chomp.Loom.Cost.Fast (fun x =>
    (Chomp.Loom.algorithm (a x).arena).atCell (c x))

/-- Proof: `Chomp.Loom.Cost.membership`. -/
def claim_cost_membership : Prop :=
  ∀ {X : Type} [Chomp.Loom.Cost.Volume X] {a : X → Chomp.Loom.Cost.Input} {j m : X → Nat},
    Chomp.Loom.Cost.Fast a → Chomp.Loom.Cost.Fast m → Chomp.Loom.Cost.Fast j → Chomp.Loom.Cost.Fast
    (fun x => (Chomp.Loom.chips (a x).arena (m x)).bit (j x))

/-- Proof: `Chomp.Loom.Cost.canonicalCost`. -/
def claim_cost_word : Prop :=
  Chomp.Loom.Cost.Fast (fun a : Chomp.Loom.Cost.Input => Chomp.Loom.instanceOf a.arena)

/-- Proof: `Chomp.Loom.Cost.polynomial_time`. -/
def claim_cost_time : Prop :=
  ∃ (u : Chomp.Loom.Cost.Input → Nat) (p : Nat → Nat), Chomp.Loom.Cost.Program (fun a :
    Chomp.Loom.Cost.Input => Chomp.Loom.instanceOf a.arena) u ∧ Chomp.Loom.Cost.Polynomial p ∧ ∀ a,
    1 + Chomp.Loom.Cost.Volume.vol a + Chomp.Loom.Cost.mass (Chomp.Loom.instanceOf a.arena) + u a ≤
    p (a.vertices + a.edges.length)

/-- Proof: `Chomp.Loom.Cost.table_time`. -/
def claim_cost_shift : Prop :=
  ∃ (u : Chomp.Loom.Cost.Input × Nat → Nat) (p : Nat → Nat), Chomp.Loom.Cost.Program (fun z :
    Chomp.Loom.Cost.Input × Nat => Chomp.Loom.tableOf z.1.arena z.2) u ∧ Chomp.Loom.Cost.Polynomial
    p ∧ ∀ z, 1 + Chomp.Loom.Cost.Volume.vol z + Chomp.Loom.Cost.mass (Chomp.Loom.tableOf z.1.arena
    z.2) + u z ≤ p (z.1.vertices + z.1.edges.length + z.2)

/-- Proof: `Chomp.Loom.Cost.Program.calls`. -/
def claim_cost_calls : Prop :=
  ∀ {X A : Type} [Chomp.Loom.Cost.Volume X] [Chomp.Loom.Cost.Volume A] {f : X → A} {u : X → Nat},
    Chomp.Loom.Cost.Program f u → ∃ l, Chomp.Loom.Cost.Calls f l ∧ ∀ x, (l x).sum = 1 +
    Chomp.Loom.Cost.Volume.vol x + Chomp.Loom.Cost.Volume.vol (f x) + u x ∧ ∀ j ∈ l x, 0<j

/-- Proof: `Chomp.Loom.Cost.repricing`. -/
def claim_cost_pricing : Prop :=
  ∃ u l, Chomp.Loom.Cost.Program (fun a : Chomp.Loom.Cost.Input => Chomp.Loom.instanceOf a.arena) u
    ∧ Chomp.Loom.Cost.Calls (fun a : Chomp.Loom.Cost.Input => Chomp.Loom.instanceOf a.arena) l ∧ (∀
    a, (l a).sum = 1 + Chomp.Loom.Cost.Volume.vol a + Chomp.Loom.Cost.mass (Chomp.Loom.instanceOf
    a.arena) + u a ∧ ∀ j ∈ l a, 0<j) ∧ ∀ q, Chomp.Loom.Cost.Polynomial q → ∃ p,
    Chomp.Loom.Cost.Polynomial p ∧ ∀ a, ((l a).map q).sum ≤ p (a.vertices + a.edges.length)

end RefereeStatement
