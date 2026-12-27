module

public import Proof.Pulse

@[expose] public section

namespace Thin.Fold
open Across

variable {r t a b : Int}

private def Clears (r b p u v : Int) (g : Int → Int) :=
    (p=0 → u=0 → g 2=1) ∧
    (b=r+1 → v=1 → 1≤g (r-(r-p)%2)) ∧
    (b=r+1 → v=0 → g r≤1)

private theorem fill (R : Params r t a) (rt : r%2=0)
    (lb : 5≤b) (hb : b≤r+1) (odd : b%2=1)
    (edge : t=r-2 → b=r+1)
    (four : t=r-3 → a=1 → b=r+1)
    {g j : Int → Int} (X : Centre b a g) (Y : Centre b ((a+1-t)%2) j)
    (W : Patch (region 2 b t ((a+1-t)%2)) (tips t g j))
    (bare : t=r-2 → ∀ k, 2≤k → k≤r → j k=0)
    (ends : ∀ u v, Flags r t a (1+(r+1-b)/2) u v →
      Clears r b a u v g ∧
      Clears r b ((a+1-t)%2) ((u+1-t)%2) ((v+1-t)%2) j) : Equipped r t a := by
  have ⟨_,tp,_,al,ah,_⟩ := R
  obtain ⟨u,v,H⟩ := R.flags (1+(r+1-b)/2) (by intro e; have := edge e; omega)
    (by intro e _ i; have := four e i; omega)
  obtain ⟨⟨s,l,w⟩,z,y,x⟩ := ends u v H
  have h := H.diff
  have even : (r+1-b)%2=0 := by omega
  refine ⟨u,v,rate b a g,rate b ((a+1-t)%2) j,?_⟩
  refine ⟨?_,X.meter lb hb even al ah H.u H.u' H.v H.v' h s l w,
    Y.meter lb hb even (by omega) (by omega) (by omega) (by omega) (by omega)
      (by omega) (by omega) z y x,H.first,H.second,H.third,H.fourth,?_⟩
  · have top := bands 0 2 t ((a+1-t)%2) tp (by decide)
    have bot := bands b (r+1) t ((a+1-t)%2) tp even
    rw [show ((a+1-t)%2+1-t)%2=a by omega] at top bot
    exact stack (stack top W (by omega) (by omega)) bot (by omega) hb
  intro d _ k low high
  have := edge d
  unfold rate mix
  rw [ite_eq_left (by omega),ite_eq_right (by omega),bare d k low high]

private theorem evenEven (R : Params r t a) (even : r%2=0) (et : t%2=0) :
    Equipped r t a := by
  have ⟨_,tp,_,al,ah,thin⟩ := R
  have lo : 2≤t := by omega
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
  · apply fill (b:=t+3) R even (by omega) (by omega) (by omega) (by intros;omega)
      (by intros;omega) (Centre.sparks (by omega)) Centre.blank
    · rw [show (0+1-t)%2=1 by omega]
      exact blockEven t lo et
    · exact fun _ _ _ _ => rfl
    intro u v H
    have d := H.third
    have g := H.diff
    have vu := H.u
    have vl := H.v
    have vt := H.v'
    unfold Clears sparks blank
    have endv : t+3=r+1 → v=1 := by intro h; have := d (by omega); omega
    constructor <;> refine ⟨?_,?_,?_⟩ <;> intros
    all_goals first | omega | (repeat split) <;> omega
  apply fill (b:=t+3) R even (by omega) (by omega) (by omega) (by intros; omega)
    (by intros;omega) Centre.blank (j:=sparks)
  · rw [show (1+1-t)%2=0 by omega]
    exact Centre.sparks (by omega)
  · rw [show (1+1-t)%2=0 by omega]
    exact blockMirror t lo et
  · intros; omega
  intro u v H
  have := H.second rfl
  have := H.diff
  unfold Clears sparks
  constructor <;> refine ⟨?_,?_,?_⟩ <;> intros
  all_goals first | omega | rfl

private theorem evenOdd (R : Params r t a) (even : r%2=0) (et : t%2=1) (tl : 3≤t) :
    Equipped r t a := by
  have ⟨_,_,_,al,ah,_⟩ := R
  rcases (show a=0 ∨ a=1 by omega) with rfl|rfl
  · apply fill (b:=t+2) R even (by omega) (by omega) (by omega) (by intros;omega)
      (by intros;omega) (Centre.sparks (by omega)) (j:=dots)
    · rw [show (0+1-t)%2=0 by omega]; exact Centre.dots
    · rw [show (0+1-t)%2=0 by omega]
      apply (blockLow t tl et).same (fun _ => Iff.rfl)
      intro x good
      unfold region at good
      unfold tips dots
      by_cases e : x.2=0
      · rw [ite_eq_left (show x.1%2=0 by omega)]
      simp [e]
    · intros; omega
    intro u v H
    have := H.first rfl (by omega)
    unfold Clears
    constructor <;> refine ⟨?_,?_,?_⟩ <;> intros <;> omega
  apply fill (b:=t+4) R even (by omega) (by omega) (by omega) (by intros;omega)
    (by intros;omega) (Centre.peak (by omega)) Centre.blank
  · rw [show (1+1-t)%2=1 by omega]
    exact blockHigh t tl et
  · intros;omega
  intro u v H
  have := H.second rfl
  unfold Clears peak blank bit
  constructor <;> refine ⟨?_,?_,?_⟩ <;> intros
  all_goals first | omega | (split <;> omega)

theorem Params.ready (R : Params r t a) : Equipped r t a := by
  have hi := R.tall
  have lo := R.positive
  by_cases h : r%2=1
  · by_cases flip : t=r-2 ∧ r%4=1
    · exact R.twisted flip.1 flip.2
    exact R.simple (.inl h) (by intro;omega)
  by_cases one : t=1
  · exact R.simple (.inr one) (by intro;omega)
  by_cases e : t%2=0
  · exact evenEven R (by omega) e
  exact evenOdd R (by omega) (by omega) (by omega)

end Thin.Fold
