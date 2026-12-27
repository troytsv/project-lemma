module

public import Proof.Long

@[expose] public section
namespace Thin.Wide.Long

variable {r l t a p : Int} {P : Int → Prop}
variable (d : Data r l t a p) (e : Along (Wire r l t a p) P) (b : Balanced r P)

include e in
theorem rightward (x : Int) (lo : 4*r+4 ≤ x) (hi : x<4*r+4+t) :
    P x ↔ P (2*r+2) := by
  apply Iff.trans _ (e .stop)
  apply Iff.symm
  apply interval lo
  intro j h g
  have step := e (.fall (j+1) (by omega) (by omega))
  rw [show j+1-1=j by omega] at step
  exact step.symm

include d e b

/-- The two chains of the shared layer and the intervening overlap
    suffice even when the overlap is empty. -/
theorem low (i : Int) (lo : 0≤i) (hi : i<a) :
    (E P i ↔ O P i) ∧ (E P i ↔ O P r) := by
  have g := d.limits
  have eq (u : Int) (x : 0≤u) (y : u<a) : E P u ↔ O P u := by
    by_cases z : u=0
    · subst u; exact e .first
    exact e (.small u (by omega) y)
  have u := e (.back 0 (by decide) (by omega))
  rw [show 2*0+2*r+3=2*r+3 by omega,show 2*0+2*r+4=2*1+2*r+2 by omega] at u
  have init := ((b.shift 1 (by decide) (by omega)).1.symm.trans u.symm).trans b.first.2
  rw [show (1:Int)-1=0 by decide] at init
  refine ⟨eq i lo hi,?_⟩
  apply Iff.trans _ init
  apply Iff.symm
  apply interval lo
  intro j h k
  have v := e (.back (j+1) (by omega) (by omega))
  rw [show 2*(j+1)+2*r+4=2*(j+2)+2*r+2 by omega] at v
  have s := ((b.shift (j+1) (by omega) (by omega)).2.symm.trans v).trans
    (b.shift (j+2) (by omega) (by omega)).1
  rw [show j+1-1=j by omega,show j+2-1=j+1 by omega] at s
  exact (eq j h (by omega)).trans s

theorem high (i : Int) (lo : p≤i) (hi : i≤r) : E P i ↔ E P r := by
  have g := d.limits
  apply interval hi
  intro j h k
  have u : P (2*(j+1)+2*r+2) ↔ P (2*(j+1)+2*r+3) := by
    by_cases f : j+1=r
    · rw [f,show 2*r+2*r+2=4*r+2 by omega,show 2*r+2*r+3=4*r+3 by omega]
      exact e (.last (by omega))
    exact e (.large _ (by omega) (by omega))
  have pt := b.shift (j+1) (by omega) (by omega)
  rw [show j+1-1=j by omega] at pt
  have z := e (.across j (by omega) k)
  rw [show 2*j+2=2*(j+1) by omega] at z
  exact ((pt.1.symm.trans u).trans pt.2).trans z

theorem across (i : Int) (lo : a≤i) (hi : i≤p) : E P i ↔ O P r := by
  have g := d.limits
  apply Iff.trans _ ((chain d).turn e)
  apply Iff.symm
  apply interval lo
  intro j h k
  have u := e (.bridge1 j h (by omega))
  rw [show 2*j+2=2*(j+1) by omega,show 2*j+2*r+4=2*(j+1)+2*r+2 by omega] at u
  have v := u.trans (b.shift (j+1) (by omega) (by omega)).1
  rw [show j+1-1=j by omega] at v
  exact v.symm

theorem gathered (i : Int) (lo : 0≤i) (hi : i≤r) :
    (E P i ↔ P 0) ∧ (O P i ↔ P 0) := by
  have g := d.limits
  have unify : O P r ↔ P 0 := (low d e b 0 (by omega) (by omega)).2.symm
  have even (j : Int) (a0 : 0≤j) (z : j≤r) : E P j ↔ P 0 := by
    apply Iff.trans _ unify
    by_cases m : j<a
    · exact (low d e b j a0 m).2
    by_cases mid : j≤p
    · exact across d e b j (by omega) mid
    exact (high d e b j (by omega) z).trans
      ((high d e b p (by omega) (by omega)).symm.trans (across d e b p (by omega) (by omega)))
  refine ⟨even i lo hi,?_⟩
  by_cases first : i<a
  · exact (low d e b i lo first).1.symm.trans (even i lo hi)
  by_cases last : i=r
  · subst i; exact unify
  by_cases acc : p≤i
  · have z := e (.across i acc (by omega))
    rw [show 2*i+2=2*(i+1) by omega] at z
    exact z.trans (even (i+1) (by omega) (by omega))
  have init := low d e b (a-1) (by omega) (by omega)
  apply Iff.trans _ (init.1.symm.trans (even (a-1) (by omega) (by omega)))
  apply Iff.symm
  apply interval (by show a-1≤i; omega)
  intro j h k
  have v := (e (.bridge0 (j+1) (by omega) (by omega))).trans
    (b.shift (j+1) (by omega) (by omega)).2
  rw [show j+1-1=j by omega] at v
  exact v.symm

omit e b in
theorem hub : Hub r l t (Wire r l t a p) := by
  have g := d.limits
  refine ⟨(slots d).toSound,cover d,?_,pin.last .west,?_⟩
  · intro x h u
    unfold inside at h
    unfold core at u
    by_cases c : x<0
    · exact (chain d).joint (slots d) x (by omega) c
    exact outer d x (by omega) (by omega)
  intro Q s B x hx
  have all := gathered d s B
  by_cases c : core r x
  · exact B.recover d.dim.step all _ c
  unfold inside at hx
  unfold core at c
  by_cases h : x<0
  · exact ((chain d).cover s x (by omega) h).trans (all r (by omega) (by omega)).2
  exact (rightward s x (by omega) (by omega)).trans (B.first.1.trans (all r (by omega) (by omega)).1)

end Thin.Wide.Long
