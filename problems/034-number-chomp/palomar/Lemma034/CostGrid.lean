module

public import Lemma034.CostBasic

@[expose] public section

namespace Chomp.Loom.Cost
open Chain

variable {X : Type} [Volume X] {a : X → Input}

private theorem arg {A : Type} [Volume A] : Fast (fun p : X × A => p.2) :=
  (show Fast (fun p : X × A => p) from Fast.id).snd

/- Case analysis only needs the tag and the fields of the selected value.
   The branch functions themselves must have programs on their full domains. -/
theorem Fast.coinCases {A : Type} [Volume A] {c : X → Coin} (hc : Fast c)
    {f : X → Coin → A}
    (hplay : Fast (fun p : X × Nat => f p.1 (.play p.2)))
    (hask : Fast (fun p : X × Nat => f p.1 (.ask p.2)))
    (hcheck : Fast (fun p : X × Nat × Bool × Bool =>
      f p.1 (.check p.2.1 p.2.2.1 p.2.2.2))) :
    Fast (fun x => f x (c x)) := by
  have pick (x : X) (z : Coin) :
      f x z =
        if (seeCoin z).1 = 0 then f x (.play (seeCoin z).2.1) else
        if (seeCoin z).1 = 1 then f x (.ask (seeCoin z).2.1) else
        f x (.check (seeCoin z).2.1 (seeCoin z).2.2.1 (seeCoin z).2.2.2) := by
    cases z <;> rfl
  rw [funext (fun x => pick x (c x))]
  have fields := hc.coinFields
  have index := Fast.id.pair fields.snd.fst
  exact fields.fst.ifeq (Fast.nat 0) (hplay.comp index)
    (fields.fst.ifeq (Fast.nat 1) (hask.comp index) (hcheck.comp (Fast.id.pair fields.snd)))

theorem Fast.rowCases {A : Type} [Volume A] {r : X → Row} (hr : Fast r)
    {f : X → Row → A}
    (hact : Fast (fun p : X × Nat => f p.1 (.act p.2)))
    (hpad : Fast (fun x : X => f x .pad))
    (hport : Fast (fun p : X × Nat × Bool => f p.1 (.port p.2.1 p.2.2)))
    (hstrip : Fast (fun p : X × Block × Bool × Bool =>
      f p.1 (.strip p.2.1 p.2.2.1 p.2.2.2))) :
    Fast (fun x => f x (r x)) := by
  have pick (x : X) (z : Row) :
      f x z =
        if (seeRow z).1 = 0 then f x (.act (seeRow z).2.1) else
        if (seeRow z).1 = 1 then f x .pad else
        if (seeRow z).1 = 2 then f x (.port (seeRow z).2.1 (seeRow z).2.2.1) else
        f x (.strip (seeRow z).2.2.2.1 (seeRow z).2.2.2.2.1 (seeRow z).2.2.2.2.2) := by
    cases z <;> rfl
  rw [funext (fun x => pick x (r x))]
  have fields := hr.rowFields
  have portArgs := fields.snd.fst.pair fields.snd.snd.fst
  exact fields.fst.ifeq (Fast.nat 0) (hact.comp (Fast.id.pair fields.snd.fst))
    (fields.fst.ifeq (Fast.nat 1) hpad
      (fields.fst.ifeq (Fast.nat 2) (hport.comp (Fast.id.pair portArgs))
        (hstrip.comp (Fast.id.pair fields.snd.snd.snd))))

/- A lookup in a table fixed by the construction expands into finitely
   many comparisons. An index past the end returns the empty list. -/
private theorem lookup {j : X → Nat} (hj : Fast j) (table : List (List Nat)) :
    Fast (fun x => table[j x]?.getD []) := by
  induction table generalizing j with
  | nil => exact Fast.const []
  | cons head tail ih =>
    have step (i : Nat) :
        (head :: tail)[i]?.getD [] = if i = 0 then head else tail[i - 1]?.getD [] := by
      cases i <;> rfl
    rw [funext (fun x => step (j x))]
    exact hj.ifeq (Fast.nat 0) (Fast.const head)
      (ih (j := fun x => j x - 1) (hj.sub (Fast.nat 1)))

theorem Fast.fixed {j : X → Nat} (hj : Fast j) :
    Fast (fun x => Chomp.Loom.fixed (j x)) :=
  lookup hj Circuit.ports

theorem Fast.panel {b : X → Bool} (hb : Fast b) :
    Fast (fun x => Chomp.Loom.panel (b x)) :=
  hb.choose (Fast.const (Chomp.Loom.fixed 3)) (Fast.const (Chomp.Loom.fixed 2))

theorem slots (ha : Fast a) : Fast (fun x => (a x).arena.slots) :=
  ha.n.add ((Fast.nat 10).mul ha.m)

private theorem gridWidth (ha : Fast a) :
    Fast (fun x => Yarn.width (a x).arena.slots) := by
  have side := (slots ha).add (Fast.nat 1)
  have sq := side.mul side
  exact sq.add ((Fast.nat 1).sub (sq.mod (Fast.nat 2)))

theorem gridLength (ha : Fast a) :
    Fast (fun x => (frame (a x).arena.net).length) :=
  (gridWidth ha).add (Fast.nat 10)

theorem copies (ha : Fast a) :
    Fast (fun x => (frame (a x).arena.net).copies) :=
  ((Fast.nat 3).mul (gridLength ha)).add (Fast.nat 16)

theorem slotsCount (ha : Fast a) :
    Fast (fun x => (frame (a x).arena.net).slots) :=
  (Fast.nat 100).mul ((((copies ha).add (gridLength ha)).add (slots ha)).add (Fast.nat 1))

/- Decode all labels, including any labels outside the active triangle. -/
private theorem requestEq (h r : Nat) :
    Glow.request h r =
      if r = 0 then .ask h else
      if r = 1 then .check h false false else
      if r = 2 then .check h false true else
      if r = 3 then .check h true false else .check h true true := by
  match r with
  | 0 | 1 | 2 | 3 => rfl
  | _ + 4 => rfl

private theorem request {h r : X → Nat} (hh : Fast h) (hr : Fast r) :
    Fast (fun x => Glow.request (h x) (r x)) := by
  simp only [requestEq]
  exact hr.ifeq (Fast.nat 0) hh.ask
    (hr.ifeq (Fast.nat 1) (hh.check (Fast.bool false) (Fast.bool false))
      (hr.ifeq (Fast.nat 2) (hh.check (Fast.bool false) (Fast.bool true))
        (hr.ifeq (Fast.nat 3) (hh.check (Fast.bool true) (Fast.bool false))
          (hh.check (Fast.bool true) (Fast.bool true)))))

private theorem decode {i : X → Nat} (ha : Fast a) (hi : Fast i) :
    Fast (fun x => Glow.decode (a x).arena (i x)) := by
  have offset := hi.sub ha.n
  exact hi.iflt ha.n hi.play (request (offset.div (Fast.nat 5)) (offset.mod (Fast.nat 5)))

private theorem faceEq (f : Bool) (i v : Nat) :
    decide (f = false ∧ i = v) = (!f && decide (i = v)) := by
  cases f <;> simp

private theorem tip {h i : X → Nat} {s f : X → Bool}
    (ha : Fast a) (hh : Fast h) (hs : Fast s) (hf : Fast f) (hi : Fast i) :
    Fast (fun x => Glow.tip (a x).arena (h x) (s x) (f x) (i x)) := by
  simp only [Glow.tip, faceEq]
  have edge := hh.div (Fast.nat 2)
  exact edge.iflt ha.m (hf.neg.and (hi.eq (ha.endpoint edge hs))) (Fast.bool false)

private theorem touchPlay {i : X → Nat} {c : X → Coin}
    (ha : Fast a) (hi : Fast i) (hc : Fast c) :
    Fast (fun x => Glow.touch (a x).arena (.play (i x)) (c x)) := by
  refine hc.coinCases (f := fun x d => Glow.touch (a x).arena (.play (i x)) d) ?_ ?_ ?_
  · exact Fast.bool false
  · exact Fast.bool true
  · exact tip ha.up arg.fst arg.snd.fst arg.snd.snd hi.up

private theorem touchAsk {h : X → Nat} {c : X → Coin}
    (hh : Fast h) (hc : Fast c) :
    Fast (fun x => Glow.touch (a x).arena (.ask (h x)) (c x)) := by
  refine hc.coinCases (f := fun x d => Glow.touch (a x).arena (.ask (h x)) d) ?_ ?_ ?_
  · exact Fast.bool true
  · exact (hh.up.mod (Fast.nat 2)).eq (arg.mod (Fast.nat 2))
  · exact arg.fst.eq hh.up

private theorem touchCheck {h : X → Nat} {s f : X → Bool} {c : X → Coin}
    (ha : Fast a) (hh : Fast h) (hs : Fast s) (hf : Fast f) (hc : Fast c) :
    Fast (fun x => Glow.touch (a x).arena (.check (h x) (s x) (f x)) (c x)) := by
  refine hc.coinCases
    (f := fun x d => Glow.touch (a x).arena (.check (h x) (s x) (f x)) d) ?_ ?_ ?_
  · exact tip ha.up hh.up hs.up hf.up arg
  · exact hh.up.eq arg
  · exact hh.up.eq arg.fst

private theorem touch {c d : X → Coin} (ha : Fast a) (hc : Fast c) (hd : Fast d) :
    Fast (fun x => Glow.touch (a x).arena (c x) (d x)) := by
  refine hc.coinCases (f := fun x z => Glow.touch (a x).arena z (d x)) ?_ ?_ ?_
  · exact touchPlay ha.up arg hd.up
  · exact touchAsk (a:=fun p => a p.1) arg hd.up
  · exact touchCheck ha.up arg.fst arg.snd.fst arg.snd.snd hd.up

private theorem initial {c : X → Coin} (hc : Fast c) :
    Fast (fun x => Glow.initial (c x)) := by
  refine hc.coinCases (f := fun _ z => Glow.initial z) ?_ ?_ ?_
  · exact Fast.bool true
  · exact (arg.mod (Fast.nat 2)).eq (Fast.nat 0)
  · exact Fast.bool false

private theorem pairTest {i j : X → Nat} (ha : Fast a) (hi : Fast i) (hj : Fast j) :
    Fast (fun x => Glow.pair (a x).arena (i x) (j x)) :=
  hj.ifeq (slots ha) (initial (decode ha hi)) (touch ha (decode ha hi) (decode ha hj))

private theorem triangleEq (i u v : Nat) :
    decide (u < v ∧ (i = u ∨ i = v)) =
      (decide (u < v) && (decide (i = u) || decide (i = v))) := by
  by_cases h : u < v
  · by_cases e : i = u <;> simp [e, h]
  · simp [h]

private theorem incident {i t : X → Nat} (ha : Fast a) (hi : Fast i) (ht : Fast t) :
    Fast (fun x => Glow.incident (a x).arena (i x) (t x)) := by
  simp only [Glow.incident, triangleEq]
  have side := (slots ha).add (Fast.nat 1)
  have u := ht.div side
  have v := ht.mod side
  exact ((u.lt v).and ((hi.eq u).or (hi.eq v))).and (pairTest ha u v)

private theorem degree {i : X → Nat} (ha : Fast a) (hi : Fast i) :
    Fast (fun x => Glow.degree (a x).arena (i x)) := by
  refine (gridWidth ha).total
    (f := fun x t => if Glow.incident (a x).arena (i x) t then 1 else 0) ?_
  exact (incident ha.up hi.up arg).choose (Fast.nat 1) (Fast.nat 0)

private theorem mismatchEq (u v : Nat) :
    decide (u ≠ v) = !(decide (u = v)) := by
  by_cases h : u = v <;> simp [h]

private theorem light {i t : X → Nat} (ha : Fast a) (hi : Fast i) (ht : Fast t) :
    Fast (fun x => Glow.light (a x).arena (i x) (t x)) := by
  simp only [Glow.light, mismatchEq]
  have diagonal := (hi.mul ((slots ha).add (Fast.nat 1))).add hi
  have target := hi.ifeq (slots ha) (Fast.nat 0) (Fast.nat 1)
  exact (incident ha hi ht).or
    ((ht.eq diagonal).and (((degree ha hi).mod (Fast.nat 2)).eq target).neg)

private theorem kindTest {t : X → Nat} (ht : Fast t) :
    Fast (fun x => kind (t x)) :=
  ht.iflt (Fast.nat 9) ht (ht.ifeq (Fast.nat 9) (Fast.nat 10) (Fast.nat 9))

private theorem bitTest {r : X → Row} {t : X → Nat}
    (ha : Fast a) (hr : Fast r) (ht : Fast t) :
    Fast (fun x => Drum.bitTest (Glow.switches (a x).arena) (r x) (t x)) := by
  refine hr.rowCases
    (f := fun x z => Drum.bitTest (Glow.switches (a x).arena) z (t x)) ?_ ?_ ?_ ?_
  · exact ((Fast.nat 10).le ht.up).and (light ha.up arg (ht.up.sub (Fast.nat 10)))
  · exact ht.eq (Fast.nat 9)
  · exact (kindTest ht.up).mem arg.fst.fixed
  · exact (kindTest ht.up).mem arg.fst.side.panel

private theorem vertices (ha : Fast a) :
    Fast (fun x => Drum.vertexIds (a x).arena.net) :=
  ((slots ha).add (Fast.nat 1)).range

private theorem loneTest {j : X → Nat} (ha : Fast a) (hj : Fast j) :
    Fast (fun x => Drum.loneTest (Glow.switches (a x).arena) (j x)) := by
  refine (vertices ha).any (f := fun x i =>
    Glow.light (a x).arena i (j x) &&
      (Drum.vertexIds (a x).arena.net).all (fun k =>
        if Glow.light (a x).arena k (j x) then decide (k = i) else true)) ?_
  refine (light ha.up arg hj.up).and ?_
  refine (vertices ha.up).all (f := fun (p : X × Nat) k =>
    if Glow.light (a p.1).arena k (j p.1) then decide (k = p.2) else true) ?_
  exact (light ha.up.up arg hj.up.up).choose (arg.eq arg.up) (Fast.bool true)

private theorem markedTest {t : X → Nat} (ha : Fast a) (ht : Fast t) :
    Fast (fun x => Drum.markedTest (Glow.switches (a x).arena) (t x)) := by
  have ink := ht.mem (Fast.const Circuit.ink)
  have pad := (ht.eq (Fast.nat 9)).and (((slots ha).mod (Fast.nat 2)).eq (Fast.nat 0))
  have lone := ((Fast.nat 10).le ht).and (loneTest ha (ht.sub (Fast.nat 10)))
  exact (ink.or pad).or lone

private theorem choices : Fast (fun _ : X => [false, true]) := Fast.const _

theorem blocks (ha : Fast a) :
    Fast (fun x => (Drum.register (Glow.switches (a x).arena)).blocks) := by
  refine choices.flatMap (f := fun x b => (List.range 5).flatMap fun d =>
    (List.range (frame (a x).arena.net).copies).map fun i => Block.mk b d i) ?_
  refine (Fast.nat 5).range.flatMap (f := fun (p : X × Bool) d =>
    (List.range (frame (a p.1).arena.net).copies).map fun i => Block.mk p.2 d i) ?_
  refine (copies ha.up.up).range.map
    (f := fun (p : (X × Bool) × Nat) i => Block.mk p.1.2 p.2 i) ?_
  exact arg.up.up.block arg.up arg

private theorem portRows :
    Fast (fun _ : X => (List.range 19).flatMap fun j => [false, true].map (Row.port j)) :=
  Fast.const _

private theorem stripRows {h : X → Block} (hh : Fast h) :
    Fast (fun x => [false, true].flatMap fun s => [false, true].map (Row.strip (h x) s)) := by
  refine choices.flatMap (f := fun x s => [false, true].map (Row.strip (h x) s)) ?_
  exact choices.map (f := fun (p : X × Bool) b => Row.strip (h p.1) p.2 b)
    (hh.up.up.strip arg.up arg)

private theorem rows (ha : Fast a) :
    Fast (fun x => Drum.enumerateRows (frame (a x).arena.net)) := by
  have acts := (vertices ha).map (f := fun _ i => Row.act i) arg.act
  have pads := ((slots ha).mod (Fast.nat 2)).ifeq (Fast.nat 0)
    (Fast.const [Row.pad]) Fast.nil
  have strips := (blocks ha).flatMap (f := fun _ h =>
    [false, true].flatMap fun s => [false, true].map (Row.strip h s)) (stripRows arg)
  exact ((acts.append pads).append portRows).append strips

private theorem complements {r : X → Row} (ha : Fast a) (hr : Fast r) :
    Fast (fun x => ((List.range (frame (a x).arena.net).length).filter
      (Drum.bitTest (Glow.switches (a x).arena) (r x))).map (Cell.comp (r x))) := by
  have ts := (gridLength ha).range.filter (f := fun x t =>
    Drum.bitTest (Glow.switches (a x).arena) (r x) t) (bitTest ha.up hr.up arg)
  exact ts.map (f := fun x t => Cell.comp (r x) t) (hr.up.compCell arg)

theorem cells (ha : Fast a) :
    Fast (fun x => (Drum.register (Glow.switches (a x).arena)).cells) := by
  have raw := (rows ha).map (f := fun _ r => Cell.raw r) arg.raw
  have comp := (rows ha).flatMap (f := fun x r =>
    ((List.range (frame (a x).arena.net).length).filter
      (Drum.bitTest (Glow.switches (a x).arena) r)).map (Cell.comp r)) (complements ha.up arg)
  have marked := (gridLength ha).range.filter
    (f := fun x t => Drum.markedTest (Glow.switches (a x).arena) t) (markedTest ha.up arg)
  exact (raw.append comp).append (marked.map (f := fun _ t => Cell.dot t) arg.dot)

end Chomp.Loom.Cost
