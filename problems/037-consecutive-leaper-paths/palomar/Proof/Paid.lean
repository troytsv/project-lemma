module

public import Proof.Account
public import Proof.FullSlots

@[expose] public section
namespace Thin.Loss.Board
open Fold Crown
variable {r a : Int} (B : Board r 2 a)
include B

/-- All the interior auxiliary incidences are now accounted for. The
two marks nearest each corner on one side supply exactly one altogether. -/
theorem account : Account B := by
  choose m v origin take using B.issue
  choose b code using fun c => B.signOf (take c)
  let label := fun j => (m j,b j)
  have hr := B.hr
  have hot (c) := (origin c).hot hr
  have inj : Function.Injective label := by
    intro i j e
    have t : m i=m j := congrArg Prod.fst e
    have o := origin i
    rw [t] at o
    exact o.source (origin j) hr
  have idle (i) : ¬rect 0 2 (r+1) (r-2) (label i).1 := (hot i).2.1
  have valid (p s) (l : slots r label p s) : inked r 2 p := by
    rcases l with g|⟨i,e⟩
    · exact points g
    have t : m i=p := congrArg Prod.fst e
    exact t ▸ (hot i).1
  have distinct (p s q t) (l : slots r label p s) (u : slots r label q t) :=
    B.mi (B.dark (valid _ _ l)) (B.dark (valid _ _ u))
  have hit (p s) (l : slots r label p s) :
      ∃ q, X r q ∧ 0<B.aux q ∧ B.aux q=B.mark p+signed s := by
    have d := valid _ _ l
    rcases l with y|⟨i,e⟩
    · obtain ⟨q,k,o,u⟩ := B.step (B.dark d) s
      refine ⟨q,B.within y ⟨B.dark d,k,o,?_⟩,o,u⟩
      unfold signed at u
      split at u <;> omega
    obtain ⟨rfl,rfl⟩ := Prod.mk.inj (show (m i,b i)=(p,s) from e)
    exact ⟨v i,(hot i).2.2,(take i).2.2.1,code i⟩
  have paid := fullSlots r B.mark B.aux label hr inj idle distinct hit
  have entry (p q) (u : B.chosen p q) (z : X r q) (out : ¬Y r p) :
      ∃ i, m i=p ∧ v i=q := by
    obtain ⟨s,e⟩ := B.signOf u
    obtain ⟨p',w,_,g⟩ := paid q z s
    have t := B.mi (B.dark (valid _ _ w)) u.1 (by omega)
    subst p'
    obtain ⟨i,f⟩ := w.resolve_left out
    obtain ⟨k,l⟩ := Prod.mk.inj (show (m i,b i)=(p,s) from f)
    have y := code i
    rw [k,l] at y
    exact ⟨i,k,B.ai (take i).2.1 u.2.1 (take i).2.2.1 (y.trans e.symm)⟩
  have slot (c p q) (j : B.chosen p q) (w : Claim r c p q) : m c=p ∧ v c=q := by
    obtain ⟨i,rfl,rfl⟩ := entry p q j (w.hot hr).2.2 (w.hot hr).2.1
    rw [w.source (origin i) hr]; exact ⟨rfl,rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro q z
    obtain ⟨p1,t1,o1,u1⟩ := paid q z false
    obtain ⟨p2,t2,o2,u2⟩ := paid q z true
    have d1 := valid _ _ t1
    have d2 := valid _ _ t2
    refine ⟨H p1,H p2,?_,B.forest.rev (B.visit d1 (ringed z) (B.ofSign d1 z o1 u1)),
      B.forest.rev (B.visit d2 (ringed z) (B.ofSign d2 z o2 u2))⟩
    intro e
    have y : p1=p2 := by simpa using congrArg readH e
    subst p1
    simp [signed] at u1 u2;omega
  · intro p q j z y
    obtain ⟨i,rfl,rfl⟩ := entry p q j z y
    exact ⟨i,origin i⟩
  intro c p q t w e d f k
  obtain ⟨rfl,rfl⟩ := slot c p q e d
  obtain ⟨rfl,rfl⟩ := slot c t w f k
  exact ⟨rfl,rfl⟩

end Thin.Loss.Board
