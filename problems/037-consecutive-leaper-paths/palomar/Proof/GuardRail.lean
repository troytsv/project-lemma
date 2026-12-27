module

public import Proof.BalanceDoor

@[expose] public section

namespace Thin.Fold.Door
variable {r i : Int} (T : Door r)

theorem detour (h : T.bend i=1) :
    2≤i ∧ i≤r-2 ∧ T.bar i=1 ∧ (i+1)%2=T.p ∧ T.e (i+1)=0 := by
  have g := T.noTurn
  have from0 : i≠0 ∧ i≠1 ∧ i≠r-1 := by
    refine ⟨?_,?_,?_⟩ <;> intro b <;> rw [b] at h <;> omega
  unfold bend bit at h
  unfold bar bit
  split at h <;> split <;> omega

theorem mainLast (e : T.main r=1) : T.v=1 := by
  have k := T.main_ok e
  have l := T.tall
  have := T.tick r (by omega) (by omega)
  have := T.stop
  have := T.outside r (by omega)
  have := T.data.bot
  have := T.data.bot'
  have := T.data.tame
  have := T.bits r
  have q := T.quota (i:=r) (by omega) (by omega)
  unfold back bit at q
  split at q <;> omega

theorem mainFree (e : T.main i=1) (h : i<r) (v : T.bar i=1) :
    i=0 ∧ T.u=1 := by
  have t := T.tall
  have g := T.main_ok e
  have := T.tick i g.1 g.2.1
  have := T.bits i
  have := T.data.value i g.1 g.2.1
  have := T.quota g.1 g.2.1
  have := T.start
  have s : i=0 → T.c i=T.u := by rintro rfl;exact T.start
  have y : i=r-1 → T.c (i+1)=T.v := fun a => T.beforeLast a g.2.2.1
  unfold main at e
  rw [ite_eq_left ⟨g.1,g.2.1⟩] at e
  unfold back next bit at e
  unfold bar bit at v
  split at v
  · split at e <;> split at e <;> omega
  omega

theorem freeSecond : T.bar 1=1 ∨ T.main 1=1 := by
  have ee := T.data.first
  have := T.tall
  have := T.bits 1
  have := T.data.value 1 (by omega) (by omega)
  by_cases d : T.p=1
  · rw [d] at ee
    unfold bar main back next bit
    rw [ite_eq_left (show 0≤(1:Int) ∧ 1≤r by omega)]
    split
    · exact .inl rfl
    split <;> split <;> omega
  left
  unfold bar bit
  split <;> omega

theorem nearTop : T.bar 0=1 ∨ T.bar 2=1 ∨ (T.main 0=1 ∧ T.next 0=1) := by
  have tall := T.tall
  by_cases z : T.p=0
  · have first := T.data.first
    rw [z] at first
    by_cases u : T.u=1
    · exact .inl (T.topEnd u)
    have v := T.data.value 0 (by omega) (by omega)
    by_cases b : T.e 0=2
    · have := T.amount 0
      have l := T.limits 0
      have := T.quota (i:=0) (by omega) (by omega)
      have h : T.back 0=0 := by unfold back bit; split <;> omega
      exact .inr (.inr (by omega))
    have w : T.u=0 := by have := T.data.top;have := T.data.top';omega
    have g : T.e 0=1 := by omega
    have k := T.data.safe z (by omega)
    have h := T.tick 0 (by omega) (by omega)
    have j := T.tick 1 (by omega) (by omega)
    have y := (T.data.value 1 (by omega) (by omega)).2.2 (by omega)
    rw [show (0:Int)+1=1 by decide,T.start,w,g] at h
    rw [show (1:Int)+1=2 by decide,h,y] at j
    right;left
    unfold bar bit
    rw [k,j]; split <;> omega
  left
  unfold bar bit
  split <;> omega

theorem twoLayers (k : Int) (lo : 1≤k) (hi : k<r) :
    T.bar (k-1)=1 ∨ T.bar k=1 := by
  unfold bar bit
  split <;> split <;> omega

theorem endChain (empty : ∀ i, 2≤i → i≤r → T.e i=0) (one : T.u=1)
    (p : T.p=1) {k : Int} (lo : 1≤k) (hi : k<r) : T.bar k=1 := by
  have := T.tall
  have z := T.start
  have := T.data.value 0 (by omega) (by omega)
  have := T.data.clear one
  rw [p] at this
  have y := T.tick 0 (by omega) (by omega)
  have i := T.tick 1 (by omega) (by omega)
  rw [show (0:Int)+1=1 by decide] at y
  rw [show (1:Int)+1=2 by decide] at i
  have c : ∀ j : Nat, 2≤(j:Int) → (j:Int)≤r → T.c j=0 := by
    intro j
    induction j with
    | zero => intros;omega
    | succ j ih =>
      intro a b
      by_cases eq : (j:Int)+1=2
      · rw [Int.natCast_succ,eq];omega
      have := ih (by omega) (by omega)
      rw [Int.natCast_succ,T.tick _ (by omega) (by omega),empty _ (by omega) (by omega)]
      omega
  by_cases d : k=1
  · subst k; unfold bar bit;split <;> omega
  have := c k.toNat (by omega) (by omega)
  rw [Int.toNat_of_nonneg (by omega)] at this
  have := empty k (by omega) (by omega)
  unfold bar bit; split <;> omega

end Thin.Fold.Door
