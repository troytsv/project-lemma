module

public import Lemma029.Bases

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

variable {n : ℕ}

def pairPerm (p : Equiv.Perm (Fin n)) : Equiv.Perm (Pair n) where
  toFun x := ⟨x.val.map p.toEmbedding,by simp [x.property]⟩
  invFun x := ⟨x.val.map p.symm.toEmbedding,by simp [x.property]⟩
  left_inv x := by ext i; simp
  right_inv x := by ext i; simp

theorem pairMem (p : Equiv.Perm (Fin n)) (x : Pair n) (i : Fin n) :
    p i ∈ (pairPerm p x).val ↔ i ∈ x.val := by
  change p i ∈ x.val.map p.toEmbedding ↔ _
  simp

theorem pairMap {i j k l : Fin n} {p : Equiv.Perm (Fin n)} {h : i≠j} {t : k≠l}
    (a : p i = k) (b : p j = l) : pairPerm p (edge i j h) = edge k l t := by
  apply same t
  · rw [← a,pairMem]; simp
  · rw [← b,pairMem]; simp

theorem common (p : Equiv.Perm (Fin n)) (x y : Pair n) :
    (∃ i, i ∈ (pairPerm p x).val ∧ i ∈ (pairPerm p y).val) ↔
      (∃ i, i ∈ x.val ∧ i ∈ y.val) := by
  constructor
  · rintro ⟨i,a,b⟩
    obtain ⟨j,rfl⟩ := p.surjective i
    exact ⟨j,(pairMem p x j).mp a,(pairMem p y j).mp b⟩
  · rintro ⟨i,a,b⟩
    exact ⟨p i,(pairMem p x i).mpr a,(pairMem p y i).mpr b⟩

theorem touchPres (p : Equiv.Perm (Fin n)) : preserves touch (pairPerm p) :=
  fun x y => and_congr (not_congr (pairPerm p).injective.eq_iff) (common p x y)

theorem pairTrans (x y : Pair n) : ∃ p, pairPerm p x = y := by
  obtain ⟨i,j,h,rfl⟩ := shape x
  obtain ⟨k,l,t,rfl⟩ := shape y
  obtain ⟨p,pi,pj⟩ := Nut19.perm_two h t
  exact ⟨p,pairMap pi pj⟩

theorem flagTrans {x y : Pair n} {i j : Fin n} (a : i ∈ x.val) (b : j ∈ y.val) :
    ∃ p : Equiv.Perm (Fin n), p i = j ∧ pairPerm p x = y := by
  obtain ⟨k,h,rfl⟩ := starts a
  obtain ⟨l,t,rfl⟩ := starts b
  obtain ⟨p,pi,pk⟩ := Nut19.perm_two h t
  exact ⟨p,pi,pairMap pi pk⟩

theorem fixed {p : Equiv.Perm (Fin n)} {i j k l : Fin n} (a : p i = j) (b : i≠k) (c : j≠l) :
    p.trans (Equiv.swap (p k) l) i = j := by
  rw [Equiv.trans_apply,Equiv.swap_apply_of_ne_of_ne (p.injective.ne b) (by rwa [a]),a]

theorem perm3 {i j k x y z : Fin n} (ij : i≠j) (ik : i≠k) (jk : j≠k)
    (xy : x≠y) (xz : x≠z) (yz : y≠z) :
    ∃ p : Equiv.Perm (Fin n), p i = x ∧ p j = y ∧ p k = z := by
  obtain ⟨p,pi,pj⟩ := Nut19.perm_two ij xy
  exact ⟨p.trans (Equiv.swap (p k) z),fixed pi ik xz,fixed pj jk yz,by simp⟩

def liftArc (R : Rel (Pair n)) := ∀ {x y u v}, R x y → R u v →
  ∃ p : Equiv.Perm (Fin n), pairPerm p x = u ∧ pairPerm p y = v

theorem touchAct : liftArc (touch (n:=n)) := by
  intro x y u v a b
  obtain ⟨i,j,k,ij,ik,jk,rfl,rfl⟩ := incident a
  obtain ⟨l,m,z,lm,lz,mz,rfl,rfl⟩ := incident b
  obtain ⟨p,pi,pj,pk⟩ := perm3 ij ik jk lm lz mz
  exact ⟨p,pairMap pi pj,pairMap pi pk⟩

theorem apartDiff {i j k l : Fin n} {h : i≠j} {t : k≠l}
    (a : apart (edge i j h) (edge k l t)) : i≠k ∧ i≠l ∧ j≠k ∧ j≠l := by
  unfold apart at a
  simp only [inside] at a
  exact ⟨fun e => a ⟨i,.inl rfl,.inl e⟩,fun e => a ⟨i,.inl rfl,.inr e⟩,
    fun e => a ⟨j,.inr rfl,.inl e⟩,fun e => a ⟨j,.inr rfl,.inr e⟩⟩

theorem apartAct : liftArc (apart (n:=n)) := by
  intro x y u v a b
  obtain ⟨i,j,ij,rfl⟩ := shape x
  obtain ⟨k,l,kl,rfl⟩ := shape y
  obtain ⟨e,f,ef,rfl⟩ := shape u
  obtain ⟨g,h,gh,rfl⟩ := shape v
  obtain ⟨ik,il,jk,jl⟩ := apartDiff a
  obtain ⟨eg,eh,fg,fh⟩ := apartDiff b
  obtain ⟨p,pi,pj,pk⟩ := perm3 ij ik jk ef eg fg
  let q := p.trans (Equiv.swap (p l) h)
  have ql : q l = h := by simp [q]
  exact ⟨q,
    pairMap (fixed pi il eh) (fixed pj jl fh),pairMap (fixed pk kl gh) ql⟩

inductive Rule where
  | meet
  | disj

namespace Rule

def link (d : Rule) : Rel (Pair n) := match d with
  | meet => touch
  | disj => apart

def val (d : Rule) (n : ℕ) : ℝ := match d with
  | meet => 2*(n-2:ℝ)
  | disj => (n-2:ℝ)*(n-3)/2

def slope (d : Rule) (n : ℕ) : ℝ := match d with
  | meet => n-4
  | disj => 3-n

variable (d : Rule)

theorem loop (p : Pair n) : ¬d.link p p := by
  cases d
  · exact fun h => h.1 rfl
  · obtain ⟨i,j,h,rfl⟩ := shape p
    exact fun k => k ⟨i,by simp⟩

theorem sym {x y : Pair n} : d.link x y → d.link y x := by
  cases d
  · rintro ⟨ne,i,a,b⟩; exact ⟨ne.symm,i,b,a⟩
  · rintro h ⟨i,a,b⟩; exact h ⟨i,b,a⟩

theorem maps (p : Equiv.Perm (Fin n)) : preserves d.link (pairPerm p) := by
  cases d
  · exact touchPres p
  · exact fun x y => not_congr (common p x y)

theorem lift : liftArc (d.link (n:=n)) := by
  cases d
  · exact touchAct
  · exact apartAct

theorem good (hn : 5≤n) : Good (d.link (n:=n)) (d.val n) := by
  have hv : (5:ℝ) ≤ n := by exact_mod_cast hn
  have act : arcs (d.link (n:=n)) := by
    intro x y u v a b
    obtain ⟨p,px,py⟩ := d.lift a b
    exact ⟨pairPerm p,d.maps p,px,py⟩
  refine ⟨fun _ _ => d.sym,?_,act,?_,?_⟩
  · cases d <;> simp only [val]
    · linarith
    · have a : (0:ℝ) < n-2 := by linarith
      have b : (0:ℝ) < n-3 := by linarith
      positivity
  · cases d
    · exact touchReg
    · exact disjointReg hn
  · cases d
    · exact touchInj hn
    · exact disjointInj hn

theorem delta (g : Pair n → ℝ) (i j : Fin n) :
    starSum (row d.link g) i - starSum (row d.link g) j =
    d.slope n * (starSum g i - starSum g j) := by
  cases d
  · simp only [link,slope,starTouch]; ring
  · simp only [link,slope,starApart]; ring

theorem positive (hn : 5≤n) : 0 < d.val n * (n-2:ℝ) + 2*d.slope n := by
  have hv : (5:ℝ) ≤ n := by exact_mod_cast hn
  cases d <;> simp only [val,slope]
  · nlinarith
  · have e : 0 < ((n:ℝ)-3) * (n-4) * n := by
      have a : (0:ℝ) < n-3 := by linarith
      have b : (0:ℝ) < n-4 := by linarith
      positivity
    linarith
end Rule

theorem apartGood : Good (apart (n:=6)) 6 := by
  have h := Rule.good .disj (n:=6) (by decide)
  norm_num [Rule.link,Rule.val] at h
  exact h

end NutInc
