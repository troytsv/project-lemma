module

public import Lemma034.Atoms

@[expose] public section

/- Peel off the atoms when one of them covers every nonatom. -/

namespace Chomp.Fan
open Numbers Series Exchange Box

variable {S U V : Pool} {m b x y z a d j f n k N : Nat}

def Flat (S U : Pool) := ∀ i, safe U i → Atom S i

theorem flat_rule (g : Numerical S m) (q : Down S U N) (p : Flat S U) :
    Losing S U ↔ num N (low S U)%2=0 := by
  generalize hn : num N U = k
  revert U
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro U q p hk
    rw [q.play g]
    have step (x : Nat) (a : safe U x) :
        Losing S (remove S U x) ↔ num N (low S U)%2=1 := by
      rw [ih _ (Nat.lt_of_lt_of_eq (q.size g a) hk) (q.cut g x)
        (fun _ h => p _ ⟨h.1.1,h.2⟩) rfl]
      have := q.lost g ⟨p x a,a.1⟩
      omega
    constructor
    · intro stop
      apply Classical.byContradiction
      intro odd
      obtain ⟨x,_,h⟩ := nonempty (show num N (low S U)≠0 by omega)
      have a : safe U x := ⟨h.2,h.1.1.2⟩
      exact stop ⟨x,a,(step x a).mpr (by omega)⟩
    rintro even ⟨x,a,h⟩
    have := (step x a).mp h
    omega

def Over (S U : Pool) (b : Nat) :=
  ∀ y, safe U y → ¬Atom S y → above S b y

def peel (S U : Pool) (b : Nat) : Pool := fun z => S z ∧ U (b+z)

theorem Down.peeled (q : Down S U N) (a : S b) (g : Numerical S m) :
    Down S (peel S U b) N where
  bd p := Nat.lt_of_le_of_lt (Nat.le_add_left _ _) (q.bd p.2)
  sub p := p.1
  pred := by
    rintro x y h qy ⟨z,v,e⟩
    exact ⟨h,q.pred (g.add a h) qy.2 ⟨z,v,by omega⟩⟩

theorem Over.keep (u : Over S U b) (x : Nat) : Over S (remove S U x) b :=
  fun y h => u y ⟨h.1.1,h.2⟩

theorem Over.clear (u : Over S U b) : Flat S (remove S U b) := by
  intro y h
  exact Classical.byContradiction fun a => h.1.2 (u y ⟨h.1.1,h.2⟩ a)

theorem Over.absent (a : Atom S b) (q : Down S U N)
    (u : Over S U b) (h : ¬U b) : Flat S U := by
  intro y hy
  exact Classical.byContradiction fun e => h (q.pred a.1.1 hy.1 (u y hy e))

theorem Over.flat_below (g : Numerical S m) (a : Atom S b)
    (q : Down S U N) (u : Over S U b)
    (h : num N (low S U)%2=1) : ¬Losing S U := by
  by_cases v : U b
  · have := q.lost g ⟨a,v⟩
    exact fun p => losing_excludes p b ⟨v,a.1.2⟩
      ((flat_rule g (q.cut g b) u.clear).mpr (by omega))
  rw [flat_rule g q (u.absent a q v)]
  omega

theorem peel_move (S U : Pool) (b z : Nat) :
    peel S (remove S U (b+z)) b=remove S (peel S U b) z := by
  funext y
  have h : above S (b+z) (b+y) ↔ above S z y := by
    constructor <;> rintro ⟨w,q,e⟩ <;> exact ⟨w,q,by omega⟩
  simp only [peel,remove,h,and_assoc]

theorem high (a : Atom S b) (h : safe (peel S U b) z) :
    safe U (b+z) ∧ ¬ Atom S (b+z) := by
  exact ⟨⟨h.1.2,by have := h.2;omega⟩,
    fun v => (v.2 b z a.1.1 h.1.1 rfl).elim a.1.2 h.2⟩

theorem common (g : Numerical S m) (a : Atom S b) (q : Down S U N) (u : Over S U b) :
    Losing S U ↔ num N (low S U)%2=0 ∧ Losing S (peel S U b) := by
  generalize hn : num N U = k
  revert U
  induction k using Nat.strongRecOn with
  | ind k ih =>
    intro U q u hk
    have cut (z : Nat) (h : safe (peel S U b) z) :
        Losing S (remove S U (b+z)) ↔
        num N (low S U)%2=0 ∧ Losing S (remove S (peel S U b) z) := by
      obtain ⟨p,c⟩ := high a h
      have r : safe S (b+z) := ⟨q.sub p.1,p.2⟩
      have small := q.size g p
      rw [ih _ (by exact Nat.lt_of_lt_of_eq small hk) (q.cut g _) (u.keep _) rfl,
        unchanged g r c,peel_move]
    constructor
    · intro lose
      have l : num N (low S U)%2=0 :=
        Classical.byContradiction fun e => u.flat_below g a q (by omega) lose
      refine ⟨l,((q.peeled a.1.1 g).play g).mpr ?_⟩
      rintro ⟨z,h,c⟩
      exact losing_excludes lose _ (high a h).1 ((cut z h).mpr ⟨l,c⟩)
    rintro ⟨l,p⟩
    apply (q.play g).mpr
    rintro ⟨y,h,c⟩
    by_cases v : Atom S y
    · have := q.lost g ⟨v,h.1⟩
      exact (u.keep y).flat_below g a (q.cut g y) (by omega) c
    obtain ⟨z,s,rfl⟩ := u _ h v
    have t : z≠0 := by rintro rfl;exact v (by simpa)
    have w : safe (peel S U b) z := ⟨⟨s,h.1⟩,t⟩
    exact losing_excludes p z w ((cut z w).mp c).2

end Chomp.Fan
