module

public import Proof.Assemble
public import Proof.Thirds
public import Proof.Gather

@[expose] public section

namespace Thin.Wide

/-- One-sided turns for fewer than two step lengths of excess.
    With a longer fringe the right width is twice the rounded-up
    half of the number of pairs. -/
theorem arc {r n : Nat} (hr : 3≤r) (lower : 4*r+4≤n) (upper : n<8*r+4) :
    TwoLists r n ∧ ClosedSeed r n := by
  let e : Int := n-4*(r:Int)-4
  have bounds : 0≤e ∧ e<4*(r:Int) ∧ (n:Int)=4*r+4+e := by dsimp [e]; omega
  by_cases short : e<2*(r:Int)
  · let a : Int := r-e/2
    have d : Short.Data r e a := by dsimp only [a]; constructor <;> omega
    exact seeds (by constructor <;> omega) (by omega) (Short.hub d)
  let h := e/2
  let a : Int := r-h/2
  let p := h-h/2
  let t := 2*p
  let l := e-t
  have d : Long.Data r l t a p := by
    dsimp only [l,t,a,p,h]
    constructor
    · constructor <;> omega
    all_goals omega
  exact seeds d.dim (by dsimp only [l]; omega) (Long.hub d)

/-- The general transfer is now missing at most the first odd residue.
    No assumption about the larger representative in the same class. -/
theorem arc_sharp {r n : Nat} (hr : 3≤r) (lower : 4*r+2≤n)
    (skip : n%(4*r+2)≠1) : Sharp r n := by
  let w := 4*r+2
  let q := n/w
  let m := n%w
  have q1 : 0<q := Nat.div_pos lower (by unfold w; omega)
  have h : w*q+m=n := Nat.div_add_mod n w
  have g : m<w := Nat.mod_lt n (by unfold w; omega)
  change m≠1 at skip
  by_cases e : m=0
  · exact sharp_multiples hr q q1 (by rw [e,Nat.add_zero] at h; exact h.symm)
  have wm : w=4*r+2 := rfl
  obtain ⟨O,C⟩ := arc (n:=w+m) hr (by omega) (by omega)
  have ds : w*(q-1)+w=w*q := by rw [← Nat.mul_succ,show (q-1).succ=q by omega]
  have eq : n=w+m+w*(q-1) := by omega
  rw [eq]
  exact from_seed hr (by omega) O C (q-1) rfl

end Thin.Wide
