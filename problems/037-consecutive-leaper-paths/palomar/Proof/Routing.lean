module

public import Proof.Sheet

@[expose] public section
namespace Thin.Wide

/-- Both outside layers impose the same pairing on the 2r+2
    core indices of their neighbours. -/
def Paired (r : Int) (P : Int → Prop) :=
  (∀ i, 0 ≤ i → i < r → (P i ↔ P (i+r+2))) ∧ (P r ↔ P (r+1))

def bank (P : Int → Prop) (p i : Int) := P (2*i+p)

def Balanced (r : Int) (P : Int → Prop) := Paired r (bank P 0) ∧ Paired r (bank P 1)

structure Size (r l t : Int) : Prop where
  step : 3 ≤ r
  left : 0 ≤ l
  left' : l ≤ 2*r
  right : 0 ≤ t
  right' : t ≤ 2*r

theorem Size.flip {r l t : Int} (h : Size r l t) : Size r t l :=
  ⟨h.step,h.right,h.right',h.left,h.left'⟩

/-- p is the column parity of the extreme level. -/
structure Cap (r l t p : Int) (R : Lines) : Prop extends Sound r l t R where
  main : ∀ x, inside r l t x → x%2=p → Joint R x
  port : ∀ x, core r x → x%2≠p → Port R x
  absent : ∀ x, ¬ core r x → x%2≠p → Passive R x
  bars : ∀ x, 0≤x → x<2*r+2 → x%2=p →
    pin R x (x+r+1) ∧ pin R (x+2*r+2) (x+r+1)
  turns : ∀ P, Along R P → Paired r (bank P (1-p))
  fill : ∀ P, Along R P → ∀ b : Prop,
    (∀ x, core r x → x%2≠p → (P x ↔ b)) →
    ∀ x, inside r l t x → x%2=p → (P x ↔ b)

/-- A plain interior layer passes on the index unchanged, inserting
    the extra marks in just the higher of its two levels. -/
structure Plain (r l t p : Int) (R : Lines) : Prop extends Sound r l t R where
  port : ∀ x, core r x → Port R x
  main : ∀ x, inside r l t x → ¬core r x → x%2=p → Joint R x
  absent : ∀ x, ¬core r x → x%2≠p → Passive R x
  straight : ∀ P, Along R P → ∀ i, 0≤i → i<2*r+2 → (P (2*i) ↔ P (2*i+1))
  fill : ∀ P, Along R P → ∀ b : Prop,
    (∀ x, core r x → (P x ↔ b)) →
    ∀ x, inside r l t x → ¬core r x → x%2=p → (P x ↔ b)

/-- Layer 1 is shared between levels 1 and 2. Its wiring connects
    everything once both endpoint pairings have been supplied. -/
structure Hub (r l t : Int) (R : Lines) : Prop extends Sound r l t R where
  port : ∀ x, core r x → Port R x
  main : ∀ x, inside r l t x → ¬core r x → Joint R x
  contact : pin R (-l) (r-l)
  total : ∀ P, Along R P → Balanced r P → ∀ x, inside r l t x → (P x ↔ P 0)

theorem Paired.congr {r : Int} {P Q : Int → Prop} (h : Paired r P) (hr : 3≤r)
    (e : ∀ i, 0≤i → i<2*r+2 → (P i ↔ Q i)) : Paired r Q := by
  constructor
  · intro i hi hj
    exact (e _ hi (by omega)).symm.trans ((h.1 i hi hj).trans (e _ (by omega) (by omega)))
  exact (e r (by omega) (by omega)).symm.trans (h.2.trans (e _ (by omega) (by omega)))

theorem Paired.flip {r : Int} {P : Int → Prop} (h : Paired r P) :
    Paired r (fun i => P (2*r+1-i)) := by
  constructor
  · intro i hi hj
    have e := (h.1 (r-1-i) (by omega) (by omega)).symm
    dsimp only
    rwa [show 2*r+1-i=r-1-i+r+2 by omega,show 2*r+1-(i+r+2)=r-1-i by omega]
  dsimp only
  rw [show 2*r+1-r=r+1 by omega,show 2*r+1-(r+1)=r by omega]
  exact h.2.symm

theorem Cap.flip {r l t : Int} {R : Lines} (h : Cap r t l 0 R) (hr : 3≤r) :
    Cap r l t 1 (reflected r R) := by
  refine ⟨h.toSound.reflect,?_,?_,?_,?_,?_,?_⟩
  · intro x hx p
    exact (h.main _ (by unfold inside at *; omega) (by omega)).reflect
  · intro x hx p
    exact (h.port _ (by unfold core at *; omega) (by omega)).reflect
  · intro x hx p
    exact (h.absent _ (by unfold core at *; omega) (by omega)).reflect
  · intro x lo hi p
    obtain ⟨a,b⟩ := h.bars (2*r+1-x) (by omega) (by omega) (by omega)
    rw [pin.reflect,pin.reflect,show 4*r+3-(x+2*r+2)=2*r+1-x by omega,
        show 4*r+3-(x+r+1)=2*r+1-x+r+1 by omega, show 4*r+3-x=2*r+1-x+2*r+2 by omega]
    exact ⟨b,a⟩
  · intro P e
    apply (h.turns _ e.reflect).flip.congr hr
    intro i _ _
    dsimp only [bank]
    rw [show 4*r+3-(2*(2*r+1-i)+(1-0))=2*i+(1-1) by omega]
  intro P e b f x hx px
  have k := h.fill _ e.reflect b
  have a := k (fun z hz pz => f _ (by unfold core at *; omega) (by omega)) (4*r+3-x)
    (by unfold inside at *; omega) (by omega)
  rwa [show 4*r+3-(4*r+3-x)=x by omega] at a

end Thin.Wide
