module

public import Proof.Beat

@[expose] public section

namespace Thin.Fold
namespace Across
variable {l h t p : Int}

/-- One free end per side in each pair of rows. The second row can be
    the globally even one. -/
theorem bands (l h t p : Int) (_tp : 1≤t) (even : (h-l)%2=0) :
    Patch (region l h t p) (tips t (beat ((p+1-t)%2)) (beat p)) := by
  let tau : Int → Int := fun i => i+1-2*((i-l)%2)
  let R : Dot → Dot → Prop := fun x y => region l h t p x ∧ 0≤y.2 ∧ y.2<t ∧
    y.1=tau x.1 ∧ (y.2=x.2+1 ∨ y.2=x.2-1)
  have legal ⦃x y⦄ (e : R x y) : region l h t p x ∧ region l h t p y ∧ ThinWrap.diag x y := by
    simp only [R,tau,region,ThinWrap.diag] at *
    omega
  refine ⟨R,?_,legal,?_,?_⟩
  · intro x y e
    obtain ⟨_,a,_⟩ := legal e
    refine ⟨a,?_⟩
    simp only [R,tau,region] at e
    dsimp only [tau]
    omega
  · intro x hx
    have eq : tips t (beat ((p+1-t)%2)) (beat p) x=bit (x.2=t-1)+bit (x.2=0) := by
      simp only [tips,beat,bit]
      unfold region at hx
      by_cases e : x.2=t-1
      · rw [ite_eq_left e,ite_eq_left (show x.1%2=(p+1-t)%2 by omega),ite_eq_left e]
        by_cases d : x.2=0
        · rw [ite_eq_left d,ite_eq_left (show x.1%2=p by omega),ite_eq_left d]
        simp [d]
      rw [ite_eq_right e,ite_eq_right e]
      by_cases d : x.2=0
      · rw [ite_eq_left d,ite_eq_left (show x.1%2=p by omega),ite_eq_left d]
      simp [d]
    unfold region at hx
    let a : Dot := (tau x.1,x.2-1)
    let b : Dot := (tau x.1,x.2+1)
    have prev := Tally.flag (P:=fun y => 0<x.2 ∧ y=a) (B:=0<x.2) a (fun _ => Iff.rfl)
    have next := Tally.flag (P:=fun y => x.2+1<t ∧ y=b) (B:=x.2+1<t) b (fun _ => Iff.rfl)
    have d := prev.add next (by
      rintro y ⟨_,rfl⟩ ⟨_,u⟩
      have c := congrArg Prod.snd u
      dsimp only [a,b] at c
      omega)
    refine d.eqv ?_ ?_
    · rintro ⟨i,j⟩
      simp only [a,b,R,Prod.mk.injEq,region]
      omega
    rw [eq]
    unfold bit
    split <;> split <;> split <;> split <;> omega
  intro P same ends x hx
  suffices ∀ n : Nat, ∀ y : Dot, region l h t p y → y.2 < n → P y from
    this (x.2.toNat+1) x hx (by unfold region at hx;omega)
  intro n
  induction n with
  | zero => intro y hy h; unfold region at hy;omega
  | succ n ih =>
    intro y hy lo
    by_cases left : y.2=0
    · apply ends y hy
      unfold region at hy
      simp only [tips,beat,bit,ite_eq_left left,ite_eq_left (show y.1%2=p by omega)]
      split <;> try split <;> omega
      all_goals omega
    have e : R y (tau y.1,y.2-1) := by
      refine ⟨hy,?_,?_,rfl,.inr rfl⟩ <;> unfold region at hy <;> dsimp only <;> omega
    exact (same e).mpr (ih _ (legal e).2.1 (by dsimp only; omega))

def mix (b : Int) (e f : Int → Int) (k : Int) := if k<b then e k else f k

theorem stack {b : Int} {e f u v : Int → Int}
    (q : Patch (region l b t p) (tips t e f))
    (s : Patch (region b h t p) (tips t u v)) (lb : l≤b) (bh : b≤h) :
    Patch (region l h t p) (tips t (mix b e u) (mix b f v)) := by
  classical
  apply (q.join s (by intro z i j; unfold region at *;omega)).same
  · intro z; unfold region; omega
  intro z hz
  by_cases lt : z.1<b
  · have atLeft : region l b t p z := hz.elim id (fun k => False.elim (by unfold region at k; omega))
    simp [atLeft,tips,mix,lt]
  have notLeft : ¬region l b t p z := fun k => lt k.2.1
  simp [notLeft,tips,mix,lt]

end Across
end Thin.Fold
