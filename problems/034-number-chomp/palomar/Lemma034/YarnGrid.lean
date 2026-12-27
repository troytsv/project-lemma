module

public import Lemma034.Loom

@[expose] public section

namespace Chomp.Loom
open Numbers Series Box
namespace Yarn
variable {Z : Chain.Net} {i j k t x y n : Nat}

/- The switch is the final vertex. Assign one slot to each ordered pair,
   using the strict upper triangle for edges and the diagonal for parity.
   Empty slots, including all absent edges, still count towards the width. -/
def width (n : Nat) :=
  (n+1)*(n+1) + (1 - ((n+1)*(n+1))%2)

def slot (n x y : Nat) := x*(n+1)+y

theorem inside (a : x≤n) (b : y≤n) : slot n x y < width n := by
  have h : slot n x y < (n+1)*(n+1) :=
    less_pack (v:=0) (Nat.lt_succ_of_le a) (Nat.lt_succ_of_le b)
  unfold width
  omega

theorem distinct (b : y≤n) (d : j≤n) (e : slot n x y=slot n i j) :
    x=i ∧ y=j :=
  Series.unpack (Nat.lt_succ_of_le b) (Nat.lt_succ_of_le d) e

def edge (Z : Chain.Net) (x y : Nat) :=
  (y=Z.n ∧ Z.head x) ∨ (y<Z.n ∧ Z.link x y)

def base (Z : Chain.Net) (i t : Nat) :=
  ∃ x y, x<y ∧ y≤Z.n ∧ t=slot Z.n x y ∧ (i=x ∨ i=y) ∧ edge Z x y

def target (Z : Chain.Net) (i : Nat) := if i=Z.n then 0 else 1

def wire (Z : Chain.Net) (i t : Nat) :=
  base Z i t ∨ (t=slot Z.n i i ∧ num (width Z.n) (base Z i)%2≠target Z i)

theorem parity (a : i≤Z.n) : num (width Z.n) (wire Z i)%2=target Z i := by
  by_cases eq : num (width Z.n) (base Z i)%2=target Z i
  · have e : num (width Z.n) (wire Z i)=num (width Z.n) (base Z i) :=
      Chain.boxeq fun _ _ => ⟨fun h => h.resolve_right (fun f => f.2 eq), Or.inl⟩
    exact e ▸ eq
  have e : num (width Z.n) (wire Z i)=num (width Z.n) (base Z i)+1 := by
    apply Chain.strip (inside a a) (Or.inr ⟨rfl,eq⟩)
    intro u
    constructor
    · intro p
      refine ⟨.inl p,?_⟩
      obtain ⟨x,y,lt,b,q,_⟩ := p
      intro g
      have := distinct b a (q.symm.trans g)
      omega
    · exact fun h => h.1.resolve_right (fun f => h.2 f.1)
  have le : target Z i≤1 := by unfold target; split <;> omega
  omega

theorem shape (a : i≤Z.n) (h : wire Z i t) :
    ∃ x y, x≤y ∧ y≤Z.n ∧ t=slot Z.n x y ∧ (i=x ∨ i=y) ∧ (x<y → edge Z x y) := by
  rcases h with ⟨x,y,lt,b,q,m,v⟩|⟨q,_⟩
  · exact ⟨x,y,Nat.le_of_lt lt,b,q,m,fun _ => v⟩
  exact ⟨i,i,Nat.le_refl _,a,q,.inl rfl,fun g => False.elim (Nat.lt_irrefl _ g)⟩

theorem endpoints (a : i≤Z.n) (b : y≤Z.n) (q : t=slot Z.n x y)
    (w : wire Z i t) : i=x ∨ i=y := by
  obtain ⟨u,v,_,d,e,m,_⟩ := shape a w
  obtain ⟨rfl,rfl⟩ := distinct b d (q.symm.trans e)
  exact m

theorem thin (a : i≤Z.n) (b : j≤Z.n) (c : k≤Z.n) (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (p : wire Z i t) (q : wire Z j t) (r : wire Z k t) : False := by
  obtain ⟨x,y,_,d,e,m,_⟩ := shape a p
  have := endpoints b d e q
  have := endpoints c d e r
  omega

theorem meet (lt : i<j) (b : j≤Z.n) :
    (wire Z i t ∧ wire Z j t) ↔ t=slot Z.n i j ∧ edge Z i j := by
  constructor
  · rintro ⟨p,q⟩
    obtain ⟨x,y,xy,d,e,m,h⟩ := shape (by omega) p
    have := endpoints b d e q
    have ix : i=x := by omega
    have jy : j=y := by omega
    subst x y
    exact ⟨e,h lt⟩
  rintro ⟨e,h⟩
  exact ⟨.inl ⟨i,j,lt,b,e,.inl rfl,h⟩,.inl ⟨i,j,lt,b,e,.inr rfl,h⟩⟩

theorem joint (lt : i<j) (b : j≤Z.n) :
    (num (width Z.n) (fun t => wire Z i t ∧ wire Z j t)%2=1 ↔ edge Z i j) := by
  by_cases h : edge Z i j
  · have e : num (width Z.n) (fun t => wire Z i t ∧ wire Z j t)=1 :=
      Chain.cardOne (inside (by omega : i≤Z.n) b) ((meet lt b).mpr ⟨rfl,h⟩)
        (fun _ m => ((meet lt b).mp m).1)
    rw [e]
    exact iff_of_true rfl h
  have e : num (width Z.n) (fun t => wire Z i t ∧ wire Z j t)=0 :=
    Chain.empty fun _ m => h ((meet lt b).mp m).2
  rw [e]
  exact iff_of_false (by decide) h

theorem neighbours (a : i<Z.n) (b : j<Z.n) (ne : i≠j) :
    (num (width Z.n) (fun t => ¬wire Z Z.n t ∧ wire Z i t ∧ wire Z j t)%2=1 ↔
      Z.link i j) := by
  have e : num (width Z.n) (fun t => ¬wire Z Z.n t ∧ wire Z i t ∧ wire Z j t) =
      num (width Z.n) (fun t => wire Z i t ∧ wire Z j t) :=
    Chain.boxeq fun _ _ => ⟨And.right,fun h =>
      ⟨thin (Nat.le_of_lt a) (Nat.le_of_lt b) (Nat.le_refl _) ne
        (Nat.ne_of_lt a) (Nat.ne_of_lt b) h.1 h.2,h⟩⟩
  rw [e]
  rcases Nat.lt_or_gt_of_ne ne with lt|gt
  · rw [joint lt (Nat.le_of_lt b)]
    exact ⟨fun h => (h.resolve_left (fun v => Nat.ne_of_lt b v.1)).2,
      fun h => .inr ⟨b,h⟩⟩
  have flip : num (width Z.n) (fun t => wire Z i t ∧ wire Z j t) =
      num (width Z.n) (fun t => wire Z j t ∧ wire Z i t) :=
    Chain.boxeq fun _ _ => and_comm
  rw [flip,joint gt (Nat.le_of_lt a)]
  exact ⟨fun h => Z.rev (h.resolve_left (fun v => Nat.ne_of_lt a v.1)).2,
    fun h => .inr ⟨a,Z.rev h⟩⟩

end Yarn
open Yarn

noncomputable def diagram (Z : Chain.Net) : Grid Z where
  count := width Z.n
  on := wire Z
  odd := by unfold width; omega
  gate := by rw [parity (Nat.le_refl _)]; simp [target]
  row i h := by rw [parity (Nat.le_of_lt h)]; simp [target,Nat.ne_of_lt h]
  head i h := by
    rw [joint h (Nat.le_refl _)]
    exact ⟨fun g => (g.resolve_right (fun p => Nat.lt_irrefl _ p.1)).2,
      fun g => .inl ⟨rfl,g⟩⟩
  link _ _ := neighbours
  few _ _ _ a b c ij ik jk _ _ := thin a b c ij ik jk

theorem diagram_width (Z : Chain.Net) : (diagram Z).count ≤ (Z.n+2)^2 := by
  change width Z.n ≤ _
  have h : (Z.n+1)*(Z.n+1) < (Z.n+2)*(Z.n+2) := by
    rw [Nat.mul_succ (Z.n+2) (Z.n+1),Nat.succ_mul (Z.n+1) (Z.n+1)]
    omega
  rw [Nat.pow_two]
  unfold width
  omega

theorem diagram_bound (Z : Chain.Net) : (diagram Z).count ≤ 4*(Z.n+2)^2 := by
  have := diagram_width Z
  omega

end Chomp.Loom
