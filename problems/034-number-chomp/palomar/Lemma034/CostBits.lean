module

public import Lemma034.CostNames
public import Lemma034.CostGrid

@[expose] public section

namespace Chomp.Loom.Cost
open Chain
variable {X : Type} [Volume X] {a : X → Input} {i y m : X → Nat}
variable {r : X → Row} {c : X → Cell} {h : X → Block}

private theorem arg {A : Type} [Volume A] : Fast (fun p : X × A => p.2) :=
  (show Fast (fun p : X × A => p) from Fast.id).snd

private theorem codeBit {b : X → Bool} (v : Fast b) :
    Fast (fun x => if b x then 1 else 0) := v.choose (Fast.nat 1) (Fast.nat 0)

/- Reconstruct the alphabet addresses on all labels, before restricting
   to the finite lists. Two strip mates share one base address. -/
private theorem rowCode (v : Fast r) :
    Fast (fun x => Twill.code (.base (bare (r x)))) := by
  refine v.rowCases (f:=fun _ z => Twill.code (.base (bare z))) ?_ ?_ ?_ ?_
  · exact ((Fast.nat 100).mul arg).add (Fast.nat 1)
  · exact Fast.nat 6
  · exact ((Fast.nat 100).mul arg.fst).add
      (((Fast.nat 5).mul (codeBit arg.snd)).add (Fast.nat 2))
  · have u : Fast (fun p : X × Block × Bool × Bool => p.2.1) := arg.fst
    have s : Fast (fun p : X × Block × Bool × Bool => p.2.2.1) := arg.snd.fst
    have tag := (((Fast.nat 4).mul u.width).add
      ((Fast.nat 2).mul (codeBit u.side))).add (codeBit s)
    exact ((Fast.nat 100).mul u.copy).add (((Fast.nat 5).mul tag).add (Fast.nat 3))

private theorem freshCode (v : Fast h) :
    Fast (fun x => Twill.code (.fresh (h x))) := by
  have tag := ((Fast.nat 2).mul v.width).add (codeBit v.side)
  exact ((Fast.nat 100).mul v.copy).add (((Fast.nat 5).mul tag).add (Fast.nat 4))

private theorem midCode (v : Fast i) : Fast (fun x => Twill.code (.mid (i x))) :=
  ((Fast.nat 100).mul v).add (Fast.nat 0)

private theorem rank (v : Fast r) : Fast (fun x => zone (r x)) := by
  refine v.rowCases (f:=fun _ z => zone z) (Fast.nat 51) (Fast.nat 51) ?_ (Fast.nat 51)
  have e (j : Nat) (b : Bool) : zone (.port j b) =
      (if j=18 then if b then 52 else 51 else 51) := by
    cases b <;> by_cases a : j=18 <;> simp [zone,last,a]
  simp only [e]
  exact arg.fst.ifeq (Fast.nat 18)
    (arg.snd.choose (Fast.nat 52) (Fast.nat 51)) (Fast.nat 51)

private theorem riseCost (v : Fast r) : Fast (fun x => up (r x)) := by
  refine v.rowCases (f:=fun _ z => up z) (Fast.nat 0) (Fast.nat 0) (Fast.nat 0) ?_
  have e (h : Block) (s t : Bool) : up (.strip h s t) =
      (if t then 10+2*h.d else 0) := by cases t <;> rfl
  simp only [e]
  exact arg.snd.snd.choose ((Fast.nat 10).add ((Fast.nat 2).mul arg.fst.width)) (Fast.nat 0)

private theorem radixCost (z : Fast a) :
    Fast (fun x => radix (frame (a x).arena.net)) :=
  (Fast.nat 65536).mul (((((Fast.nat 4).mul (slotsCount z)).add (Fast.nat 4)).pow 52).add
    (Fast.nat 1))

private theorem heightCost (z : Fast a) :
    Fast (fun x => scale (frame (a x).arena.net)) :=
  (Fast.nat 50).mul (radixCost z)

private theorem unitCost (z : Fast a) :
    Fast (fun x => unitSize (a x).arena.n (a x).arena.m) :=
  (heightCost z).same (fun x => exactStep (a x).arena)

private theorem rawCost (z : Fast a) (v : Fast r) :
    Fast (fun x => (algorithm (a x).arena).raw (r x)) :=
  (((rank v).mul (radixCost z)).add
    ((Fast.nat 1024).mul (nameAt (slotsCount z) (rowCode v)))).add (riseCost v)

private theorem midCost (z : Fast a) (v : Fast i) :
    Fast (fun x => (algorithm (a x).arena).mid (i x)) :=
  ((Fast.nat 50).mul (radixCost z)).add
    ((Fast.nat 1024).mul (nameAt (slotsCount z) (midCode v)))

private theorem topCost (z : Fast a) (v : Fast i) :
    Fast (fun x => (algorithm (a x).arena).top (i x)) :=
  (midCost z v).add (midCost z v)

private theorem seedCost (z : Fast a) (v : Fast h) :
    Fast (fun x => (algorithm (a x).arena).seed (h x)) :=
  ((Fast.nat 150).mul (radixCost z)).add
    ((Fast.nat 1024).mul (nameAt (slotsCount z) (freshCode v)))

private theorem cellCases {A : Type} [Volume A] (v : Fast c) {f : X → Cell → A}
    (r : Fast (fun p : X × Row => f p.1 (.raw p.2)))
    (q : Fast (fun p : X × Row × Nat => f p.1 (.comp p.2.1 p.2.2)))
    (d : Fast (fun p : X × Nat => f p.1 (.dot p.2))) :
    Fast (fun x => f x (c x)) := by
  have e (x : X) (y : Cell) :
      f x y =
      let p := seeCell y
      if p.1=0 then f x (.raw p.2.1) else
      if p.1=1 then f x (.comp p.2.1 p.2.2) else f x (.dot p.2.2) := by
    cases y <;> rfl
  rw [funext (fun x => e x (c x))]
  have p := v.cellFields
  exact p.fst.ifeq (Fast.nat 0) (r.comp (Fast.id.pair p.snd.fst))
    (p.fst.ifeq (Fast.nat 1) (q.comp (Fast.id.pair p.snd))
      (d.comp (Fast.id.pair p.snd.snd)))

theorem atCell (z : Fast a) (v : Fast c) :
    Fast (fun x => (algorithm (a x).arena).atCell (c x)) := by
  refine cellCases v (f:=fun x t => (algorithm (a x).arena).atCell t) ?_ ?_ ?_
  · exact rawCost z.up arg
  · exact (topCost z.up arg.snd).sub (rawCost z.up arg.fst)
  · exact midCost z.up arg

private abbrev reg (u : Input) := Drum.register (Glow.switches u.arena)
private abbrev script (u : Input) := algorithm u.arena

private theorem eCost (z : Fast a) (v : Fast y) :
    Fast (fun x => Reed.eBit (script (a x)) (reg (a x)) (y x)) := by
  refine (cells z).any
    (f:=fun x d => decide (y x = (script (a x)).atCell d)) ?_
  exact v.up.eq (atCell z.up arg)

private theorem tCost (z : Fast a) (v : Fast y) :
    Fast (fun x => Reed.tBit (script (a x)) (y x)) := by
  refine (gridLength z).range.any
    (f:=fun x j => decide (y x = (script (a x)).top j)) ?_
  exact v.up.eq (topCost z.up arg)

private theorem pairCost (z : Fast a) (v : Fast y) :
    Fast (fun x => Reed.pairBit (script (a x)) (reg (a x)) (y x)) := by
  refine (cells z).any (f:=fun x d => (reg (a x)).cells.any fun e =>
    decide (y x = (script (a x)).atCell d + (script (a x)).atCell e)) ?_
  refine (cells z.up).any (f:=fun p e =>
    decide (y p.1 = (script (a p.1)).atCell p.2 + (script (a p.1)).atCell e)) ?_
  exact v.up.up.eq ((atCell z.up.up arg.up).add (atCell z.up.up arg))

private theorem both (r t s w : Nat) :
    decide (r ≠ t ∧ s = r+w) = (!(decide (r=t)) && decide (s=r+w)) := by
  by_cases h : r=t <;> simp [h]

private theorem seedBitCost (z : Fast a) (v : Fast y) :
    Fast (fun x => Reed.seedBit (script (a x)) (reg (a x)) (y x)) := by
  let test := fun (u : Input) (y : Nat) (h : Block) (d : Cell) =>
    decide ((script u).atCell d ≠ (script u).point h false ∧
      (script u).seed h = (script u).atCell d + y)
  refine (blocks z).any
    (f:=fun x h => (reg (a x)).cells.any (test (a x) (y x) h)) ?_
  refine (cells z.up).any (f:=fun p => test (a p.1) (y p.1) p.2) ?_
  have value := atCell (z.up (B:=Block) |>.up (B:=Cell)) arg
  have b : Fast (fun p : (X × Block) × Cell => p.1.2) := arg.up
  have mark := rawCost z.up.up (b.strip (Fast.bool false) (Fast.bool false))
  simp only [test,both]
  exact ((value.eq mark).neg).and ((seedCost z.up.up b).eq (value.add v.up.up))

private theorem wCost (z : Fast a) (v : Fast y) :
    Fast (fun x => Reed.wBit (script (a x)) (reg (a x)) (y x)) :=
  ((tCost z v).neg.and (pairCost z v)).or (seedBitCost z v)

private theorem bandCost (z : Fast a) (v : Fast y) :
    Fast (fun x => Reed.bandBit (script (a x)) (reg (a x)) (y x)) := by
  have low := (Fast.nat 24).mul (heightCost z)
  have high := (Fast.nat 48).mul (heightCost z)
  have e := low.ifle v (eCost z (v.sub low)) (Fast.bool false)
  have w := high.ifle v (wCost z (v.sub high)) (Fast.bool false)
  exact ((Fast.nat 54).mul (heightCost z)).ifle v (Fast.bool true)
    ((v.eq (Fast.nat 0)).or (e.or w))

/-- This is the actual test in the canonical generator, at an arbitrary
    position and shift, with no hypothesis on their sizes. -/
theorem membership (z : Fast a) (s : Fast m) (v : Fast y) :
    Fast (fun x => (chips (a x).arena (m x)).bit (y x)) :=
  v.ifeq (Fast.nat 0) (Fast.bool true)
    (s.ifle v (bandCost z (v.sub s)) (Fast.bool false))

theorem tableCost (z : Fast a) (s : Fast m) :
    Fast (fun x => tableOf (a x).arena (m x)) := by
  have length := s.add ((Fast.nat 54).mul (unitCost z))
  exact length.range.map (f:=fun x j => !((chips (a x).arena (m x)).bit j))
    (membership z.up s.up arg).neg

theorem canonicalCost : Fast (fun a : Input => instanceOf a.arena) :=
  tableCost Fast.id ((Fast.nat 80).mul (unitCost Fast.id))

/-- Endpoint magnitudes cost at most a quadratic in the two record counts.
    This is where the explicit representation of vertices matters. -/
theorem input_bound (a : Input) :
    vol a ≤ a.vertices + a.edges.length * (1+2*a.vertices) := by
  have h := listBound (l:=a.edges) (n:=2*a.vertices) (by
    intro p hp
    have v := a.valid p hp
    change p.1 + p.2 ≤ 2*a.vertices
    omega)
  exact Nat.add_le_add_left h _

private def envelope (n : Nat) := n + n * (1 + 2*n)
private theorem quadratic : Polynomial envelope :=
  .add .variableP (.mul .variableP (.add (.constant 1) (.mul (.constant 2) .variableP)))

private theorem envelopeBound (a : Input) :
    vol a ≤ envelope (a.vertices+a.edges.length) := by
  apply Nat.le_trans (input_bound a)
  unfold envelope
  exact Nat.add_le_add (Nat.le_add_right _ _)
    (Nat.mul_le_mul (Nat.le_add_left _ _) (by omega))

/-- One finite program and one polynomial for all valid input records.
    The program outputs the entire word, including the bit at zero. -/
theorem polynomial_time :
    ∃ t p, Program (fun a : Input => instanceOf a.arena) t ∧ Polynomial p ∧
      ∀ a, bill (fun g : Input => instanceOf g.arena) t a ≤ p (a.vertices+a.edges.length) := by
  obtain ⟨t,r,q,v,h⟩ := canonicalCost
  exact ⟨t,_,r,v.comp quadratic,fun a => Nat.le_trans (h a) (v.mono (envelopeBound a))⟩

/-- Optional shift supplied as a unary integer. The dependence on its
    magnitude is necessary since the written word includes that prefix. -/
theorem table_time :
    ∃ t p, Program (fun a : Input × Nat => tableOf a.1.arena a.2) t ∧ Polynomial p ∧
      ∀ a, bill (fun g : Input × Nat => tableOf g.1.arena g.2) t a ≤
        p (a.1.vertices+a.1.edges.length+a.2) := by
  have z : Fast (fun a : Input × Nat => tableOf a.1.arena a.2) :=
    tableCost Fast.id.fst Fast.id.snd
  obtain ⟨t,r,q,v,h⟩ := z
  refine ⟨t,_,r,v.comp (quadratic.add .variableP),fun a => Nat.le_trans (h a) (v.mono ?_)⟩
  exact Nat.add_le_add
    (Nat.le_trans (envelopeBound a.1) (quadratic.mono (Nat.le_add_right _ _))) (Nat.le_add_left _ _)


end Chomp.Loom.Cost
