module

public import Selectors
public import Toggles
public import Uniform
public import Mathlib.Data.Finset.Powerset

@[expose] public section
namespace Thin.Gem
open ThinWrap Square Finset Zebra

abbrev Keys (r : ℕ) := Fin r × Fin r

variable {r m : ℕ} {c : Bool}

def ij (u : Keys r) : V := (u.1.val,u.2.val)

theorem below_key (u : Keys r) : below r (ij u) := by
  have a := u.1.isLt
  have b := u.2.isLt
  simp only [below,ij]
  omega

def choice (u : Keys r) := indexPoint r (ij u)

theorem choice_one (i j : Keys r) (e : choice i=choice j) : i=j := by
  have d := index_inj (below_key i) (below_key j) e
  simp only [ij,Prod.mk.injEq] at d
  exact Prod.ext (Fin.ext (by omega)) (Fin.ext (by omega))

theorem example_trace (hr : 3≤r) (c : Bool) :
    ∃ T : Trace V, Route r T ∧ limitAt r c ≤ T.n ∧
      (c=true → hop r T.last T.first) ∧
      (c=false → T.first=tipA r ∧ T.last=tipB r) ∧ Rich r T := by
  cases c
  · obtain ⟨Q,t,b,f,g,k⟩ := book hr
    exact ⟨Q,t,b,by simp,fun _ => ⟨f,g⟩,k⟩
  obtain ⟨Q,t,h,b,k⟩ := wheel hr
  exact ⟨Q,t,b,fun _ => h,by simp,k⟩

theorem display (hr : 3≤r) (c : Bool) (A : Finset (Keys r)) :
    ∃ T : Trace V, Route r T ∧ limitAt r c ≤ T.n ∧
      (c=true → hop r T.last T.first) ∧
      (c=false → T.first=tipA r ∧ T.last=tipB r) ∧
      ∀ i, T.Has (spare r (choice i)) ↔ i ∈ A := by
  have g : 3≤(r:Int) := by omega
  obtain ⟨Q,h,l,b,e,k⟩ := example_trace hr c
  have ok (i : Keys r) : usable r (choice i) := index_ok g (below_key i)
  obtain ⟨T,n,d,q,x,y⟩ := vary g h choice choice_one ok
    (fun i => (k _ (ok i)).1) (fun i => (k _ (ok i)).2) (fun i => decide (i∈A))
  refine ⟨T,d,by omega,fun s => x (b s),?_,fun i => (q i).trans decide_eq_true_iff⟩
  intro s
  obtain ⟨a,w⟩ := e s
  have secure (i : Keys r) : stair r (choice i) ≠ Q.first ∧ stair r (choice i) ≠ Q.last := by
    rw [a,w]
    have small := (stair_data g (ok i).1).2.1
    simp only [tipA,tipB,Ne,Prod.ext_iff]
    omega
  exact ⟨(y secure).1.trans a,(y secure).2.trans w⟩

theorem exact_read (hr : 3≤r) {T : Trace V} (w : Route r T) (l : limitAt r c ≤ T.n)
    (z : c=true → hop r T.last T.first) :
    ∃ f : Fin (limitAt r c) → Sq r, IsPath (Leap r) f ∧ (c=true → Closes (Leap r) f) ∧
      T.n=limitAt r c ∧ ∀ i, coords (f i)=toPoint (T.f i.val) := by
  obtain ⟨P,e,p,close,read⟩ := portray w
  have large := nontrivial hr c
  have exactN : T.n=limitAt r c := by
    apply Nat.le_antisymm _ l
    rw [←e]
    cases c
    · obtain ⟨f,t,_⟩ := read_trail p rfl
      exact (cap (c:=false) hr t (by simp)).1
    obtain ⟨f,t,a⟩ := read_loop (close (z rfl)) rfl (by omega)
    exact (cap (c:=true) hr t (fun _ => a)).1
  obtain ⟨f,t,u⟩ := read_trail p (e.trans exactN).symm
  refine ⟨f,t,?_,exactN,fun i => (u i).trans (read _)⟩
  intro b
  refine ⟨by omega,?_⟩
  intro i j hi hj
  change Jump r (coords (f i)) (coords (f j))
  rw [u,u]
  exact (close (z b)).2 ⟨i.val,j.val,by omega,by omega,.inr (.inr ⟨hj,by omega⟩),rfl,rfl⟩

end Thin.Gem
