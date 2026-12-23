module

public import Lemma032.NutOrderCells
public import Lemma032.NutOrderProducts

@[expose] public section

section
/-! The order 51 exception. Three phases of a 5 by 12 array.
In mask b the c-th bit (least significant first) encodes adjacency to c. -/
open Finset
namespace NutBlocks.Small

abbrev A := Fin 5
abbrev B := Fin 12
abbrev T := ZMod 3
abbrev X := T × A
abbrev Y := T × B

def offset : A → B → T :=
  ![![1,0,2,0,1,2,2,1,0,1,2,0],
    ![0,1,2,1,1,0,2,1,2,0,0,2],
    ![1,1,0,1,0,2,0,0,2,1,2,2],
    ![0,1,1,1,2,2,1,2,0,0,2,0],
    ![1,0,1,0,2,0,1,2,2,1,0,2]]

def mask : B → ℕ := ![422,3205,2099,880,2604,285,1928,1347,233,3160,2754,1558]
def opp : B → B := ![9,3,6,1,7,10,2,4,11,0,5,8]
def link (b c : B) : Bool := (mask b).testBit c.val

theorem symmetric : ∀ b c, link b c = link c b := by decide +kernel
theorem simple : ∀ b, link b b = false := by decide +kernel
theorem involution : ∀ b, opp (opp b) = b := by decide +kernel

def board : Board T A B where
  L := fun x y => x.2 ≠ y.2
  R := fun x y => x.1 = y.1 ∧ link x.2 y.2
  C := fun x y => x.1 = y.1 + offset x.2 y.2
  ls := fun e => Ne.symm e
  rs := fun e => ⟨e.1.symm,(symmetric _ _).trans e.2⟩
  li := fun _ h => h rfl
  ri := fun x h => by have := h.2; rw [simple] at this; contradiction

theorem degree : ∀ b : B, ∑ c, (if link b c then 1 else 0 : ℕ) = 5 := by
  decide +kernel

set_option maxHeartbeats 500000 in
theorem gram : ∀ b c : B, ∑ k, (if link b k && link k c then 1 else 0 : ℕ) =
    (if b=c then 3 else 0) + (if opp b=c then 0 else 2) := by
  decide +kernel

set_option maxHeartbeats 500000 in
theorem distance : ∀ i j : A, i ≠ j → ∀ z : T,
    ∑ b : B, (if offset j b - offset i b = z then 1 else 0 : ℕ) = 4 := by
  decide +kernel

set_option maxHeartbeats 500000 in
theorem mixed : ∀ (i : A) (c : B) (z : T),
    ∑ b : B, (if link b c ∧ offset i b = z then 1 else 0 : ℕ) =
      (if offset i c = z then 1 else 2) := by
  decide +kernel

end NutBlocks.Small
end

section
namespace NutBlocks.Small
open Board

/-- The first two coordinates describe a permutation and a phase increment
on the five letters. The last permutation acts on the twelve right cells. -/
structure Spin where
  α : A → A
  e : A → T
  β : B → B

namespace Spin

def valid (s : Spin) : Prop :=
  (∀ i j, s.α i = s.α j → i=j) ∧ (∀ b c, s.β b = s.β c → b=c) ∧
  (∀ i b, offset (s.α i) (s.β b) = offset i b + s.e i) ∧
  (∀ b c, link (s.β b) (s.β c) = link b c)

def turn (s : Spin) (x : X) : X := (x.1+s.e x.2,s.α x.2)
def turnY (s : Spin) (y : Y) : Y := (y.1,s.β y.2)

def Realized (p : X → X) (q : Y → Y) :=
  ∃ f g, board.Motion f g ∧ (∀ x, f.1 x = p x) ∧ ∀ y, g.1 y = q y

theorem move (s : Spin) (h : s.valid) : Realized s.turn s.turnY := by
  have a : Function.Injective s.α := fun {_ _} => h.1 _ _
  have b : Function.Injective s.β := fun {_ _} => h.2.1 _ _
  have x : Function.Injective s.turn := by
    rintro ⟨i,u⟩ ⟨j,v⟩ m
    have w := a (congrArg Prod.snd m)
    change u=v at w
    subst v
    exact Prod.ext (add_right_cancel (congrArg Prod.fst m)) rfl
  have y : Function.Injective s.turnY :=
    fun u v m => Prod.ext (show (s.turnY u).1 = (s.turnY v).1 from congrArg Prod.fst m)
      (b (congrArg Prod.snd m))
  let P (Z : Type) [Fintype Z] (f : Z → Z) (e : Function.Injective f) :=
    Equiv.ofBijective f ((Fintype.bijective_iff_injective_and_card f).mpr ⟨e,rfl⟩)
  refine ⟨(P X _ x,P A _ a),(P Y _ y,P B _ b),⟨fun _ => rfl,fun _ => rfl,?_,?_,?_⟩,
    fun _ => rfl,fun _ => rfl⟩
  · exact fun _ _ => not_congr a.eq_iff
  · intro u v
    exact and_congr Iff.rfl (congrArg (· = true) (h.2.2.2 u.2 v.2)).to_iff
  · intro u v
    change u.1+s.e u.2 = v.1+offset (s.α u.2) (s.β v.2) ↔ u.1 = v.1+offset u.2 v.2
    rw [h.2.2.1,← add_assoc,add_left_inj]

theorem shift (r : T) :
    Realized (fun x => (x.1+r,x.2)) (fun y => (y.1+r,y.2)) := by
  let p : Equiv.Perm T := Equiv.addRight r
  refine ⟨(p.prodCongr 1,1),(p.prodCongr 1,1),⟨fun _ => rfl,fun _ => rfl,fun _ _ => Iff.rfl,
    fun _ _ => and_congr p.injective.eq_iff Iff.rfl,?_⟩,fun _ => rfl,fun _ => rfl⟩
  intro x y
  change x.1+r = y.1+r+offset x.2 y.2 ↔ x.1 = y.1+offset x.2 y.2
  rw [add_right_comm y.1,add_left_inj]

end Spin

def three : Spin := ⟨![0,2,3,1,4],
  ![1,2,1,0,2],
  ![5,4,3,7,6,8,1,2,0,10,11,9]⟩

theorem three_ok : three.valid := by
  unfold Spin.valid; decide +kernel

def five : Spin := ⟨![1,2,3,4,0],
  ![2,1,2,1,0],
  ![0,8,7,11,10,1,4,5,2,9,3,6]⟩

theorem five_ok : five.valid := by
  unfold Spin.valid; decide +kernel

end NutBlocks.Small
end

section
namespace NutBlocks.Small

structure Track where
  x : X
  y : X
  u : Y
  v : Y

def start : Track := ⟨(1,0),(1,1),(0,0),(0,1)⟩

def possible (t : Track) :=
  ∃ f g, board.Motion f g ∧ f.1 start.x = t.x ∧ f.1 start.y = t.y ∧
    g.1 start.u = t.u ∧ g.1 start.v = t.v

def push (t : Track) (k : ℕ) : Track :=
  let z := if k=1 then three else five
  ⟨z.turn t.x,z.turn t.y,z.turnY t.u,z.turnY t.v⟩

theorem act {t : Track} (w : possible t) (k : ℕ) : possible (push t k) := by
  let z := if k=1 then three else five
  have c : z.valid := by unfold z; split; exact three_ok; exact five_ok
  obtain ⟨p,q,h,m,n⟩ := z.move c
  obtain ⟨f,g,r,a,b,d,e⟩ := w
  refine ⟨_,_,h.mul r,?_,?_,?_,?_⟩
  · exact (congrArg p.1 a).trans (m _)
  · exact (congrArg p.1 b).trans (m _)
  · exact (congrArg q.1 d).trans (n _)
  · exact (congrArg q.1 e).trans (n _)

/-- Four representatives, then powers of the 3-cycle and 5-cycle. -/
def words : List (List ℕ) :=
  let a : List ℕ := [1,1,2,1,2,2,2]
  let b : List ℕ := [2,1,1,2,2]
  [[],a,b,a++b].flatMap fun base =>
    (List.range 3).flatMap fun i =>
      (List.range 5).map fun j => base ++ List.replicate i 1 ++ List.replicate j 2

def images := words.map (List.foldl push start)

theorem reaches (t : Track) (e : t ∈ images) : possible t := by
  have aux (l : List ℕ) (x : Track) (h : possible x) : possible (l.foldl push x) := by
    induction l generalizing x with
    | nil => exact h
    | cons k l ih => exact ih _ (act h k)
  obtain ⟨l,_,rfl⟩ := List.mem_map.mp e
  exact aux l start ⟨1,1,board.team.one_mem,rfl,rfl,rfl,rfl⟩

set_option maxHeartbeats 600000 in
theorem hitLeft : ∀ i j : A, i ≠ j → ∀ r : T,
    images.any (fun t => t.x.2 == i && t.y.2 == j && t.y.1 - t.x.1 == r) = true := by
  decide +kernel

set_option maxHeartbeats 600000 in
theorem hitRight : ∀ b c : B, link b c →
    images.any (fun t => t.u.2 == b && t.v.2 == c && t.u.1 == 0 && t.v.1 == 0) = true := by
  decide +kernel

set_option maxHeartbeats 600000 in
theorem hitAcross : ∀ (i : A) (b : B),
    images.any (fun t => t.x.2 == i && t.u.2 == b && t.u.1 == 0) = true := by
  decide +kernel

end NutBlocks.Small
end

section
noncomputable section
open Finset NutInc Nut19
namespace NutBlocks.Small

def total (f : X → ℝ) (i : A) := ∑ r, f (r,i)
def left (f : X → ℝ) (i : A) := (∑ j, total f j) - total f i
def right (g : Y → ℝ) (y : Y) := ∑ c, if link y.2 c then g (y.1,c) else 0
def across (g : Y → ℝ) (x : X) := ∑ b, g (x.1 - offset x.2 b,b)
def reverse (f : X → ℝ) (y : Y) := ∑ j, f (y.1+offset j y.2,j)

theorem right_reg (c : ℝ) (y : Y) : right (fun _ => c) y = 5*c := by
  have h := congrArg (fun z : ℕ => (z:ℝ)*c) (degree y.2)
  simpa only [right,Nat.cast_sum,apply_ite (fun n : ℕ => (n:ℝ)),Nat.cast_one,Nat.cast_zero,
    Nat.cast_ofNat,sum_mul,ite_mul,one_mul,zero_mul] using h

theorem left_reg (a : ℝ) (i : A) : left (fun _ => a) i = 12*a := by
  simp [left,total,A,T]
  ring

theorem right_square (g : Y → ℝ) (s : T) (b : B) :
    right (right g) (s,b) = 3*g (s,b) + 2*(∑ k, g (s,k)) - 2*g (s,opp b) := by
  simp only [right,ite_sum_zero]
  rw [sum_comm]
  have h (c : B) : (∑ k, if link b k then if link k c then g (s,c) else 0 else 0) =
      (if b=c then 3*g (s,c) else 0) + (if opp b=c then 0 else 2*g (s,c)) := by
    have e := congrArg (fun n : ℕ => (n:ℝ)*g (s,c)) (gram b c)
    simpa only [Nat.cast_sum,Nat.cast_add,apply_ite (fun n : ℕ => (n:ℝ)),
      Nat.cast_one,Nat.cast_zero,Nat.cast_ofNat,sum_mul,ite_mul,one_mul,zero_mul,
      Bool.and_eq_true,ite_and,add_mul] using e
  simp_rw [h,show ∀ c : B, (if opp b=c then (0:ℝ) else 2*g (s,c)) =
    2*g (s,c) - (if opp b=c then 2*g (s,c) else 0) by intro c; split <;> simp]
  rw [sum_add_distrib,sum_sub_distrib,← mul_sum]
  simp [add_sub_assoc]

theorem right_inj (f g : Y → ℝ) (h : ∀ y, right f y = right g y) : f = g := by
  have t (s : T) (b : B) : 3*f (s,b)+2*(∑ c, f (s,c))-2*f (s,opp b) =
      3*g (s,b)+2*(∑ c, g (s,c))-2*g (s,opp b) := by
    rw [← right_square,← right_square,funext h]
  funext ⟨s,b⟩
  have eq (i : B) : f (s,i)-g (s,i) = 2*(∑ c, g (s,c))-2*(∑ c, f (s,c)) := by
    have e := t s (opp i)
    rw [involution] at e
    linarith [t s i]
  have z := sum_congr (s₁:=univ) rfl (fun i _ => eq i)
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul] at z
  norm_num at z
  linarith [eq b]

open Classical in
theorem physical (v : NutBlocks.V T A B → ℝ) :
    InAdjKernel board.graph v ↔
      (∀ x, left (v ∘ Sum.inl) x.2 + across (v ∘ Sum.inr) x = 0) ∧
      (∀ y, reverse (v ∘ Sum.inl) y + right (v ∘ Sum.inr) y = 0) := by
  let f := v ∘ Sum.inl (β:=Y)
  let g := v ∘ Sum.inr (α:=X)
  have l (x : X) : row board.graph.Adj v (.inl x) = left f x.2 + across g x := by
    rw [row,Fintype.sum_sum_type]
    change (∑ z : X, if board.L x z then f z else 0) +
      (∑ z : Y, if board.C x z then g z else 0) = _
    congr 1
    · rw [Fintype.sum_prod_type,sum_comm,show left f x.2 = row (clique A) (total f) x.2
        from (cliqueRow _ _).symm]
      apply sum_congr rfl
      intro j _
      by_cases e : x.2 = j <;> simp [board,e,total,clique]
    · rw [Fintype.sum_prod_type,sum_comm]
      apply sum_congr rfl
      intro b _
      simp [board,← sub_eq_iff_eq_add]
  have r (y : Y) : row board.graph.Adj v (.inr y) = reverse f y + right g y := by
    rw [row,Fintype.sum_sum_type]
    change (∑ z : X, if board.C z y then f z else 0) +
      (∑ z : Y, if board.R y z then g z else 0) = _
    congr 1
    · rw [Fintype.sum_prod_type,sum_comm]
      apply sum_congr rfl
      intro i _
      let z := y.1 + offset i y.2
      rw [sum_eq_single z]
      · exact ite_eq_left rfl
      · exact fun _ _ h => ite_eq_right h
      · exact fun e => (e (mem_univ _)).elim
    · rw [Fintype.sum_prod_type,sum_comm]
      apply sum_congr rfl
      intro b _
      by_cases e : link y.2 b <;> simp [board,e]
  refine ⟨fun k => ⟨fun x => (l x).symm.trans (k _),fun y => (r y).symm.trans (k _)⟩,?_⟩
  rintro ⟨a,b⟩ (x|y)
  · exact (l x).trans (a x)
  · exact (r y).trans (b y)

end NutBlocks.Small
end
end

section
noncomputable section
open Finset NutInc
namespace NutBlocks.Small

theorem tally (test : B → Prop) [DecidablePred test] (d : B → T) (f : T → ℝ) :
    (∑ b, if test b then f (d b) else 0) =
    ∑ z, (↑(∑ b, if test b ∧ d b=z then 1 else 0 : ℕ) : ℝ)*f z := by
  simp only [Nat.cast_sum,apply_ite (fun n : ℕ => (n:ℝ)),Nat.cast_one,Nat.cast_zero,
    sum_mul,ite_mul,one_mul,zero_mul]
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  by_cases h : test i <;> simp [h]

theorem equal_counts (f : X → ℝ) (r : T) (i j : A) (d : i ≠ j) :
    ∑ b, f (r - offset i b + offset j b,j) = 4*total f j := by
  have h := tally (fun _ => True) (fun b => offset j b - offset i b) (fun z => f (r+z,j))
  simp only [ite_true,true_and,distance i j d,Nat.cast_ofNat,← mul_sum] at h
  have e : ∑ z, f (r+z,j) = total f j :=
    Equiv.sum_comp (Equiv.addLeft r) (fun z => f (z,j))
  rw [e] at h
  refine Eq.trans ?_ h
  exact sum_congr rfl (fun b _ => by rw [show r-offset i b+offset j b = r+(offset j b-offset i b) by ring])

theorem first (f : X → ℝ) (x : X) :
    across (reverse f) x = 12*f x + 4*left f x.2 := by
  simp only [across,reverse]
  rw [sum_comm,show left f x.2 = row (clique A) (total f) x.2 from (cliqueRow _ _).symm,
    row,mul_sum]
  have eq : 12*f x = ∑ j : A, if j=x.2 then 12*f x else 0 := by simp
  rw [eq,← sum_add_distrib]
  apply sum_congr rfl
  intro j _
  by_cases h : j=x.2
  · subst j
    simp [clique,B]
  · simpa [clique,h,Ne.symm h] using equal_counts f x.1 x.2 j (Ne.symm h)

theorem distinct_counts (g : Y → ℝ) (r : T) (i : A) (c : B) :
    ∑ b, (if link b c then g (r-offset i b,c) else 0) =
      2*(∑ z, g (z,c)) - g (r-offset i c,c) := by
  have h := tally (fun b => link b c = true) (offset i) (fun z => g (r-z,c))
  rw [h]
  have e : ∑ z, g (r-z,c) = ∑ z, g (z,c) :=
    Equiv.sum_comp (Equiv.subLeft r) (fun z => g (z,c))
  have v : g (r-offset i c,c) = ∑ z, if offset i c=z then g (r-z,c) else 0 := by simp
  rw [← e,v,mul_sum,← sum_sub_distrib]
  apply sum_congr rfl
  intro z _
  rw [mixed i c z]
  by_cases h : offset i c=z <;> simp [h]
  ring

theorem second (g : Y → ℝ) (x : X) :
    across (right g) x = 2*(∑ y, g y) - across g x := by
  simp only [across,right]
  rw [sum_comm,Fintype.sum_prod_type,sum_comm (f:=fun i j => g (i,j)),mul_sum,
    ← sum_sub_distrib]
  exact sum_congr rfl fun c _ => distinct_counts g x.1 x.2 c

end NutBlocks.Small
end
end

section
noncomputable section
open Finset Nut19
namespace NutBlocks.Small

theorem solve (f : X → ℝ) (g : Y → ℝ) (a : ∀ x : X, left f x.2 + across g x = 0)
    (b : ∀ y : Y, reverse f y + right g y = 0) :
    ∃ c, f = (fun _ => c) ∧ g = (fun _ => -c) := by
  have eq (x : X) : 12*f x + 5*left f x.2 + 2*(∑ y, g y) = 0 := by
    have h : across (reverse f) x + across (right g) x = 0 := by
      rw [across,across,← sum_add_distrib]
      exact sum_eq_zero (fun _ _ => b _)
    rw [first,second] at h
    linarith [a x]
  have const (r : T) (i : A) : f (r,i) = f (0,i) := by
    linarith [eq (r,i),eq (0,i)]
  have row (i : A) : total f i = 3*f (0,i) := by
    simp [total,const,T]
  have same (i : A) : f (0,i) = f (0,0) := by
    have e := eq (0,i)
    have d := eq (0,0)
    simp only [left] at e d
    linarith [row i,row 0]
  let c := f (0,0)
  have flat : f = fun _ => c := funext (fun ⟨r,i⟩ => (const r i).trans (same i))
  refine ⟨c,flat,right_inj _ _ ?_⟩
  intro y
  have w := b y
  rw [flat,reverse] at w
  simp only [sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul,Nat.cast_ofNat] at w
  rw [right_reg]
  linarith

def vector : NutBlocks.V T A B → ℝ := Sum.elim (fun _ => 1) (fun _ => -1)

theorem nut : IsNut board.graph := by
  refine ⟨inferInstance,vector,?_,fun v => ?_⟩
  · rintro (x|y) <;> simp [vector]
  rw [physical v]
  constructor
  · rintro ⟨a,b⟩
    obtain ⟨c,h,k⟩ := solve _ _ a b
    refine ⟨c,?_⟩
    rintro (x|y)
    · simpa [vector] using congrFun h x
    · simpa [vector] using congrFun k y
  · rintro ⟨c,h⟩
    have l : v ∘ Sum.inl (β:=Y) = fun _ => c := funext (fun i => by
      simpa [vector] using h (.inl i))
    have r : v ∘ Sum.inr (α:=X) = fun _ => -c := funext (fun j => by
      simpa [vector] using h (.inr j))
    rw [l,r]
    constructor
    · intro x
      rw [left_reg]
      simp [across,B]
    · intro y
      rw [right_reg]
      simp [reverse,A]

end NutBlocks.Small
end
end

section
open Nut19
namespace NutBlocks.Small

theorem startLink : board.C start.x start.u := by
  change (1:T) = 0 + offset 0 0
  decide +kernel

theorem firstEdge {x y : X} (a : board.L x y) :
    ∃ f g, board.Motion f g ∧ f.1 start.x = x ∧ f.1 start.y = y := by
  obtain ⟨t,h,v⟩ := List.any_eq_true.mp (hitLeft x.2 y.2 a (y.1-x.1))
  simp only [Bool.and_eq_true,beq_iff_eq] at v
  obtain ⟨f,g,m,p,q,_,_⟩ := reaches t h
  obtain ⟨u,w,move,b,_⟩ := Spin.shift (x.1-t.x.1)
  refine ⟨_,_,move.mul m,?_,?_⟩
  · refine (congrArg u.1 p).trans ((b t.x).trans (Prod.ext ?_ v.1.1))
    change t.x.1 + (x.1-t.x.1) = x.1
    ring
  · refine (congrArg u.1 q).trans ((b t.y).trans (Prod.ext ?_ v.1.2))
    change t.y.1 + (x.1-t.x.1) = y.1
    linear_combination v.2

theorem secondEdge {x y : Y} (a : board.R x y) :
    ∃ f g, board.Motion f g ∧ g.1 start.u = x ∧ g.1 start.v = y := by
  obtain ⟨t,h,v⟩ := List.any_eq_true.mp (hitRight x.2 y.2 a.2)
  simp only [Bool.and_eq_true,beq_iff_eq] at v
  obtain ⟨f,g,m,_,_,p,q⟩ := reaches t h
  obtain ⟨u,w,move,_,b⟩ := Spin.shift x.1
  refine ⟨_,_,move.mul m,?_,?_⟩
  · refine (congrArg w.1 p).trans ((b t.u).trans (Prod.ext ?_ v.1.1.1))
    exact (congrArg (· + x.1) v.1.2).trans (zero_add _)
  · refine (congrArg w.1 q).trans ((b t.v).trans (Prod.ext ?_ v.1.1.2))
    exact (congrArg (· + x.1) v.2).trans ((zero_add _).trans a.1)

theorem flag {x : X} {y : Y} (a : board.C x y) :
    ∃ f g, board.Motion f g ∧ f.1 start.x = x ∧ g.1 start.u = y := by
  obtain ⟨t,h,v⟩ := List.any_eq_true.mp (hitAcross x.2 y.2)
  simp only [Bool.and_eq_true,beq_iff_eq] at v
  obtain ⟨f,g,m,p,_,q,_⟩ := reaches t h
  obtain ⟨u,w,move,b,c⟩ := Spin.shift y.1
  have e : w.1 (g.1 start.u) = y := by
    refine (congrArg w.1 q).trans ((c t.u).trans (Prod.ext ?_ v.1.2))
    exact (congrArg (· + y.1) v.2).trans (zero_add _)
  refine ⟨_,_,move.mul m,Prod.ext ?_ ?_,e⟩
  · have j := (move.mixed _ _).mpr ((m.mixed _ _).mpr startLink)
    change (u.1 (f.1 start.x)).1 = (w.1 (g.1 start.u)).1 +
      offset (u.1 (f.1 start.x)).2 (w.1 (g.1 start.u)).2 at j
    rw [e,p,b] at j
    change t.x.1+y.1 = y.1 + offset t.x.2 y.2 at j
    rw [v.1.1] at j
    change (u.1 (f.1 start.x)).1 = x.1
    rw [p,b]
    exact j.trans (Eq.symm a)
  · change (u.1 (f.1 start.x)).2 = x.2
    rw [p,b]
    exact v.1.1

theorem send {Z : Type} (p q : Equiv.Perm Z) {x i j : Z} (a : p x=i) (b : q x=j) :
    (q*p⁻¹) i=j := by
  rw [← a,Equiv.Perm.mul_apply,show p⁻¹ (p x) = x from p.symm_apply_apply _,b]

theorem pattern : board.Pattern := by
  refine ⟨⟨⟨start.x,start.y,by change (0:A) ≠ 1; decide⟩,?_⟩,
    ⟨⟨start.u,start.v,rfl,by change link 0 1 = true; decide⟩,?_⟩,
    fun x => ⟨(x.1-offset x.2 0,0),(sub_add_cancel _ _).symm⟩,
    fun y => ⟨(y.1+offset 0 y.2,0),rfl⟩,?_⟩
  · intro x y i j a b
    obtain ⟨f,g,p,u,v⟩ := firstEdge a
    obtain ⟨l,r,q,w,z⟩ := firstEdge b
    exact ⟨_,_,q.mul p.inv,.inl ⟨send _ _ u w,send _ _ v z⟩⟩
  · intro x y i j a b
    obtain ⟨f,g,p,u,v⟩ := secondEdge (x:=x) (y:=y) a
    obtain ⟨l,r,q,w,z⟩ := secondEdge (x:=i) (y:=j) b
    exact ⟨_,_,(q.mul p.inv).rev,.inl ⟨send _ _ u w,send _ _ v z⟩⟩
  · intro x y i j a b
    obtain ⟨f,g,p,u,v⟩ := flag a
    obtain ⟨l,r,q,w,z⟩ := flag b
    exact ⟨_,_,q.mul p.inv,send _ _ u w,send _ _ v z⟩

theorem witness : board.Witness := by
  apply pattern.witness _ nut
  simp [NutBlocks.V,Fintype.card_sum,Fintype.card_prod,A,B,T,Nat.odd_iff,ZMod.card]

theorem exception : admits 3 :=
  ⟨T,A,B,inferInstance,inferInstance,inferInstance,ZMod.card _,Fintype.card_pos,
    Fintype.card_pos,by simp [A,B],board,witness⟩

end NutBlocks.Small
end
