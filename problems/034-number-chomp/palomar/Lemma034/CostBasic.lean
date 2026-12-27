module

public import Lemma034.CostCore

@[expose] public section

namespace Chomp.Loom.Cost
open Chain

def probe (s k : Nat) (b : Nat → Bool) : Nat :=
  Nat.rec s (fun _ v => if b v then v+1 else v) k

namespace Fast
variable {X A B : Type} [Volume X] [Volume A] [Volume B]
variable {u v : X → Nat} {b c : X → Bool} {f g : X → A} {l : X → List A}

theorem same (h : Fast f) (e : ∀ x, f x = g x) : Fast g := funext e ▸ h
theorem nat (k : Nat) : Fast (fun _ : X => k) := const k
theorem bool (k : Bool) : Fast (fun _ : X => k) := const k
theorem nil : Fast (fun _ : X => ([] : List A)) := const _
theorem ns (k : List Nat) : Fast (fun _ : X => k) := const k
theorem pad : Fast (fun _ : X => Row.pad) := const _

theorem add (a : Fast u) (d : Fast v) : Fast (fun x => u x + v x) :=
  (linear .plus (fun _ => Nat.le_refl _)).comp (a.pair d)
theorem sub (a : Fast u) (d : Fast v) : Fast (fun x => u x - v x) :=
  (linear .minus (fun p => show p.1-p.2≤p.1+p.2 by omega)).comp (a.pair d)
theorem mul (a : Fast u) (d : Fast v) : Fast (fun x => u x * v x) := by
  apply Fast.comp (f:=fun x => (u x, v x)) (v:=fun p => p.1*p.2) _ (a.pair d)
  exact atom .times (id.fst.size.mul id.snd.size)
theorem div (a : Fast u) (d : Fast v) : Fast (fun x => u x / v x) :=
  (linear .quotient (fun _ => Nat.le_trans (Nat.div_le_self _ _) (Nat.le_add_right _ _))).comp
    (a.pair d)
theorem mod (a : Fast u) (d : Fast v) : Fast (fun x => u x % v x) :=
  (linear .rem (fun _ => Nat.le_trans (Nat.mod_le _ _) (Nat.le_add_right _ _))).comp (a.pair d)
theorem pow (a : Fast u) (k : Nat) : Fast (fun x => u x ^ k) := by
  induction k with
  | zero => simp only [Nat.pow_zero]; exact nat 1
  | succ k ih => simp only [Nat.pow_succ]; exact ih.mul a

theorem testAtom {z : A → Bool} (d : Atom z) : Fast z := atom d (Small.fixed 1)
theorem eq (a : Fast u) (d : Fast v) : Fast (fun x => decide (u x = v x)) :=
  (testAtom .equal).comp (a.pair d)
theorem lt (a : Fast u) (d : Fast v) : Fast (fun x => decide (u x < v x)) :=
  (testAtom .less).comp (a.pair d)
theorem le (a : Fast u) (d : Fast v) : Fast (fun x => decide (u x ≤ v x)) :=
  (testAtom .atmost).comp (a.pair d)
theorem choose (hb : Fast b) (hf : Fast f) (hg : Fast g) :
    Fast (fun x => if b x then f x else g x) := by
  have k : Fast (fun p : Bool × A × A => if p.1 then p.2.1 else p.2.2) := by
    apply linear .test
    rintro ⟨a,b,c⟩
    simp only [pairVol,boolVol]
    split <;> omega
  exact k.comp (hb.pair (hf.pair hg))
theorem neg (h : Fast b) : Fast (fun x => !(b x)) :=
  (h.choose (bool false) (bool true)).same fun x => by cases b x <;> rfl
theorem and (h : Fast b) (d : Fast c) : Fast (fun x => b x && c x) :=
  (h.choose d (bool false)).same fun x => by cases b x <;> rfl
theorem or (h : Fast b) (d : Fast c) : Fast (fun x => b x || c x) :=
  (h.choose (bool true) d).same fun x => by cases b x <;> rfl

theorem ifeq (a : Fast u) (d : Fast v) (p : Fast f) (q : Fast g) :
    Fast (fun x => if u x = v x then f x else g x) :=
  ((a.eq d).choose p q).same fun x => by simp
theorem iflt (a : Fast u) (d : Fast v) (p : Fast f) (q : Fast g) :
    Fast (fun x => if u x < v x then f x else g x) :=
  ((a.lt d).choose p q).same fun x => by simp
theorem ifle (a : Fast u) (d : Fast v) (p : Fast f) (q : Fast g) :
    Fast (fun x => if u x ≤ v x then f x else g x) :=
  ((a.le d).choose p q).same fun x => by simp

theorem cons (a : Fast f) (d : Fast l) : Fast (fun x => f x :: l x) :=
  (extra (.cons (D:=A)) 1 (fun p => by
    change 1+vol p.1+mass p.2 ≤ vol p.1+mass p.2+1
    omega)).comp (a.pair d)

private theorem concatSize (xs ys : List A) : mass (xs ++ ys) = mass xs + mass ys := by
  induction xs with
  | nil => simp
  | cons a l ih => rw [List.cons_append, mass_cons, ih, mass_cons]; omega
theorem append {r : X → List A} (a : Fast l) (d : Fast r) :
    Fast (fun x => l x ++ r x) :=
  (linear (.cat (D:=A)) (fun p => Nat.le_of_eq (concatSize p.1 p.2))).comp (a.pair d)

private theorem flatSize (xs : List (List A)) : mass xs.flatten ≤ mass xs := by
  induction xs with
  | nil => exact Nat.le_refl _
  | cons a l ih => rw [List.flatten_cons,concatSize,mass_cons,listVol]; omega

theorem flatMap (h : Fast l) {f : X → A → List B}
    (p : Fast (fun q : X × A => f q.1 q.2)) : Fast (fun x => (l x).flatMap (f x)) := by
  have r := (linear (.concat (D:=B)) (fun v => flatSize v)).comp (h.map (f:=f) p)
  exact r

theorem length (h : Fast l) : Fast (fun x => (l x).length) :=
  (linear (.len (D:=A)) (fun t => counted t)).comp h
theorem range (h : Fast u) : Fast (fun x => List.range (u x)) := by
  have lim : Small (fun n : Nat => vol (List.range n)) := by
    apply (Small.input.mul ((Small.fixed 1).add Small.input)).below
    intro n
    have g := listBound (l:=List.range n) (n:=n) fun _ e => Nat.le_of_lt (List.mem_range.mp e)
    rw [List.length_range] at g
    exact g
  exact (atom .interval lim).comp h

theorem filter (h : Fast l) {f : X → A → Bool}
    (p : Fast (fun q : X × A => f q.1 q.2)) : Fast (fun x => (l x).filter (f x)) := by
  have r := h.flatMap (f:=fun x a => if f x a then [a] else [])
    (p.choose (id.snd.cons nil) nil)
  apply r.same
  intro x
  induction l x with
  | nil => rfl
  | cons a t ih =>
    cases e : f x a <;> simp only [List.flatMap_cons,List.filter_cons,e,ih] <;> rfl

theorem mem {m : X → List Nat} (a : Fast u) (d : Fast m) :
    Fast (fun x => decide (u x ∈ m x)) :=
  (testAtom .mem).comp (a.pair d)

theorem any (h : Fast l) {f : X → A → Bool}
    (p : Fast (fun q : X × A => f q.1 q.2)) : Fast (fun x => (l x).any (f x)) := by
  have r := h.map (f:=fun x a => if f x a then 1 else 0) (p.choose (nat 1) (nat 0))
  apply ((nat 1).mem r).same
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_true]

theorem all (h : Fast l) {f : X → A → Bool}
    (p : Fast (fun q : X × A => f q.1 q.2)) : Fast (fun x => (l x).all (f x)) := by
  apply (h.any (f:=fun x a => !(f x a)) p.neg).neg.same
  intro x
  apply Bool.eq_iff_iff.mpr
  simp [List.any_eq_false, List.all_eq_true]

theorem count {m : X → List Nat} (a : Fast m) (d : Fast u) :
    Fast (fun x => (m x).count (u x)) :=
  (linear .count fun p => Nat.le_trans List.count_le_length
    (Nat.le_trans (counted p.1) (Nat.le_add_right _ _))).comp (a.pair d)
private theorem sumSize (l : List Nat) : l.sum ≤ mass l := by
  induction l with
  | nil => exact Nat.le_refl _
  | cons a xs ih => rw [List.sum_cons, mass_cons, natVol]; omega
theorem sum {m : X → List Nat} (h : Fast m) : Fast (fun x => (m x).sum) :=
  (linear .sum sumSize).comp h

theorem total (h : Fast u) {f : X → Nat → Nat}
    (p : Fast (fun q : X × Nat => f q.1 q.2)) :
    Fast (fun x => Box.tot (u x) (f x)) := by
  apply (h.range.map (f:=f) p).sum.same
  intro x
  induction u x with
  | zero => rfl
  | succ i ih =>
    rw [List.range_succ,List.map_append,List.sum_append,ih]
    simp [Box.tot]

private theorem sizeGet (l : List A) (i : Nat) (d : A) (zero : vol d=0) :
    vol (l[i]?.getD d) ≤ mass l := by
  by_cases g : i < l.length
  · rw [List.getElem?_eq_getElem g]
    exact atMost (List.getElem_mem g)
  rw [List.getElem?_eq_none (by omega : l.length≤i)]
  exact Nat.le_trans (Nat.le_of_eq zero) (Nat.zero_le _)

theorem get {m : X → List Nat} (h : Fast m) (a : Fast u) :
    Fast (fun x => (m x)[u x]?.getD 0) :=
  (linear .get fun p => Nat.le_trans (sizeGet p.1 p.2 0 rfl)
    (Nat.le_add_right _ _)).comp (h.pair a)

theorem n {i : X → Input} (h : Fast i) : Fast (fun x => (i x).arena.n) :=
  (linear .vertices (fun _ => Nat.le_add_right _ _)).comp h

theorem edgeList {i : X → Input} (h : Fast i) : Fast (fun x => (i x).edges) :=
  (linear .edges (fun _ => Nat.le_add_left _ _)).comp h

theorem m {i : X → Input} (h : Fast i) : Fast (fun x => (i x).arena.m) := h.edgeList.length

theorem endpoint {i : X → Input} (h : Fast i) (a : Fast u) (q : Fast b) :
    Fast (fun x => (i x).arena.vertex (u x) (b x)) := by
  have z := (linear .indexPair fun p => Nat.le_trans (sizeGet p.1 p.2 (0,0) rfl)
    (Nat.le_add_right _ _)).comp (h.edgeList.pair a)
  exact q.choose z.snd z.fst

theorem scan {s k : X → Nat} (h : Fast s) {b : X → Nat → Bool} (r : Fast k)
    (p : Fast (fun z : X × Nat => b z.1 z.2)) :
    Fast (fun x => probe (s x) (k x) (b x)) := by
  let a := fun x i => probe (s x) i (b x)
  have inc (x : X) (i : Nat) : a x i ≤ s x+i := by
    induction i with
    | zero => exact Nat.le_refl _
    | succ j ih =>
      change (if b x (a x j) then a x j+1 else a x j) ≤ _
      split <;> omega
  have z : Fast (fun p : X × Nat × Nat => p.2.2) := id.snd.snd
  have step := (p.comp (id.fst.pair z)).choose (z.add (nat 1)) z
  have bound : Small (fun q : X × Nat => vol (a q.1 q.2)) :=
    ((h.up.add id.snd).size).below (fun q => inc q.1 q.2)
  exact (loop a h step (fun _ => rfl) (fun _ _ => rfl) bound).comp (id.pair r)

theorem table (tab : Nat → List Nat) (step : Nat × List Nat → Nat)
    (pr : Fast step) (start : tab 0=[]) (next : ∀ i, tab (i+1)=tab i ++ [step (i,tab i)])
    (bd : ∀ i x, x ∈ tab i → x ≤ cost i) : Fast tab := by
  have len (i : Nat) : (tab i).length=i := by
    induction i with
    | zero => rw [start]; rfl
    | succ i ih => rw [next, List.length_append, ih]; rfl
  have cap : Fast (fun p : Unit × Nat => cost p.2) :=
    (((nat 4).mul id.snd).add (nat 4)).pow 52
  have space : Small (fun p : Unit × Nat => vol (tab p.2)) := by
    apply ((id.snd.mul ((nat 1).add cap)).size).below
    intro p
    have b := listBound (l:=tab p.2) (n:=cost p.2) (bd p.2)
    rw [len] at b
    exact b
  have k : Fast (fun p : Unit × Nat × List Nat => p.2.2 ++ [step p.2]) :=
    id.snd.snd.append ((pr.comp id.snd).cons nil)
  exact (loop (fun _ i => tab i) nil k (fun _ => start) (fun _ i => next i) space).comp
    ((const ()).pair id)

variable {r : X → Row} {d : X → Block}

theorem play (h : Fast u) : Fast (fun x => Coin.play (u x)) :=
  (linear .play fun _ => Nat.le_refl _).comp h
theorem ask (h : Fast u) : Fast (fun x => Coin.ask (u x)) :=
  (linear .ask fun _ => Nat.le_refl _).comp h
theorem check (h : Fast u) (a : Fast b) (z : Fast c) :
    Fast (fun x => Coin.check (u x) (b x) (c x)) :=
  (linear .check fun _ => Nat.le_refl _).comp (h.pair (a.pair z))
theorem act (h : Fast u) : Fast (fun x => Row.act (u x)) :=
  (linear .act fun _ => Nat.le_refl _).comp h
theorem port (h : Fast u) (a : Fast b) : Fast (fun x => Row.port (u x) (b x)) :=
  (linear .port fun _ => Nat.le_refl _).comp (h.pair a)
theorem strip (h : Fast d) (a : Fast b) (z : Fast c) :
    Fast (fun x => Row.strip (d x) (b x) (c x)) :=
  (linear .strip fun _ => Nat.le_refl _).comp (h.pair (a.pair z))
theorem raw (h : Fast r) : Fast (fun x => Cell.raw (r x)) :=
  (linear .raw fun _ => Nat.le_refl _).comp h
theorem compCell (h : Fast r) (a : Fast u) : Fast (fun x => Cell.comp (r x) (u x)) :=
  (linear .complement fun _ => Nat.le_refl _).comp (h.pair a)
theorem dot (h : Fast u) : Fast (fun x => Cell.dot (u x)) :=
  (linear .dot fun _ => Nat.le_refl _).comp h
theorem block (h : Fast b) (a : Fast u) (z : Fast v) :
    Fast (fun x => Block.mk (b x) (u x) (v x)) :=
  (linear .block fun p => show 1+p.2.1+p.2.2≤1+(p.2.1+p.2.2) by omega).comp
    (h.pair (a.pair z))
theorem side (h : Fast d) : Fast (fun x => (d x).b) := (testAtom .side).comp h
theorem width (h : Fast d) : Fast (fun x => (d x).d) :=
  (linear .width fun p => show p.d≤1+p.d+p.i by omega).comp h
theorem copy (h : Fast d) : Fast (fun x => (d x).i) :=
  (linear .copy fun p => show p.i≤1+p.d+p.i by omega).comp h

theorem coinFields {i : X → Coin} (h : Fast i) : Fast (fun x => seeCoin (i x)) := by
  have e (c : Coin) : vol (seeCoin c) ≤ vol c + 4 := by
    change vol (seeCoin c) ≤ coinSize c + 4
    cases c <;> simp only [seeCoin,pairVol,boolVol,natVol,coinSize] <;> omega
  exact (extra .coinFields 4 e).comp h

theorem rowFields (h : Fast r) : Fast (fun x => seeRow (r x)) := by
  have e (c : Row) : vol (seeRow c) ≤ vol c + 8 := by
    have b (v : Block) : vol v = 1+v.d+v.i := rfl
    change vol (seeRow c) ≤ rowSize c + 8
    cases c <;> simp only [seeRow,pairVol,boolVol,natVol,b,rowSize,blockSize] <;> omega
  exact (extra .rowFields 8 e).comp h

theorem cellFields {i : X → Cell} (h : Fast i) : Fast (fun x => seeCell (i x)) := by
  have e (c : Cell) : vol (seeCell c) ≤ vol c + 2 := by
    have b (v : Row) : vol v = rowSize v := rfl
    change vol (seeCell c) ≤ cellSize c + 2
    cases c <;> simp only [seeCell,pairVol,b,natVol,cellSize,rowSize] <;> omega
  exact (extra .cellFields 2 e).comp h

end Fast
end Chomp.Loom.Cost
