module

public import Proof.Stone

@[expose] public section
namespace Thin.Gem
open ThinWrap
variable {r a b : Int} {p q : V}

private def flankCoord (r x s : Int) := x/2 + if s=1 then 2*r+1 else 0

private theorem horizontal (r a : Int) (p : V) (h : p.1%2=0) :
    side r a p = (r+p.1/2,flankCoord r p.2 (sigma r a p)) := by
  unfold side
  exact ite_eq_left h

private theorem vertical (r a : Int) (p : V) (h : p.1%2≠0) :
    side r a p = (flankCoord r p.1 (sigma r a p),r+p.2/2) := by
  unfold side
  exact ite_eq_right h

private theorem sideInfo (hr : 3≤r) (hp : panels r a p) :
    within r (side r a p) ∧ (medial r (side r a p).1 ↔ ¬medial r (side r a p).2) ∧
      (medial r (side r a p).1 ↔ p.1%2=0) := by
  have pos := hp.2
  unfold site at pos
  by_cases h : p.1%2=0
  · rw [horizontal r a p h]
    dsimp only [within, medial, flankCoord]
    split <;> omega
  · rw [vertical r a p h]
    dsimp only [within, medial, flankCoord]
    split <;> omega

theorem side_data (hr : 3≤r) (hp : panels r a p) :
    within r (side r a p) ∧ (medial r (side r a p).1 ↔ ¬medial r (side r a p).2) :=
  ⟨(sideInfo hr hp).1, (sideInfo hr hp).2.1⟩

-- The checkerboard bit records the panel, with a correction for vertical sites.
private theorem sideBit (hp : panels r a p) :
    ((side r a p).1+(side r a p).2+p.1%2)%2 = a := by
  have ha := hp.1
  by_cases h : p.1%2=0
  · rw [horizontal r a p h]
    dsimp only [flankCoord, sigma]
    split <;> omega
  · rw [vertical r a p h]
    dsimp only [flankCoord, sigma]
    split <;> omega

private theorem readFlank {x y s t : Int}
    (lx : 0≤x) (ux : x≤2*r) (ly : 0≤y) (uy : y≤2*r)
    (ox : x%2=1) (oy : y%2=1) (eq : flankCoord r x s = flankCoord r y t) :
    x = y := by
  unfold flankCoord at eq
  split at eq <;> split at eq <;> omega

theorem side_inj (hr : 3≤r) (hp : panels r a p) (hq : panels r b q)
    (eq : side r a p = side r b q) : a=b ∧ p=q := by
  have test := (sideInfo hr hp).2.2
  rw [eq] at test
  have same := test.symm.trans (sideInfo hr hq).2.2
  have bp := sideBit hp
  rw [eq] at bp
  have pa := hp.2
  have qa := hq.2
  unfold site at pa qa
  have point : p=q := by
    by_cases h : p.1%2=0
    · have k := same.mp h
      rw [horizontal r a p h, horizontal r b q k] at eq
      have x : r+p.1/2 = r+q.1/2 := congrArg Prod.fst eq
      have y : p.2=q.2 := readFlank pa.2.2.1 pa.2.2.2.1 qa.2.2.1 qa.2.2.2.1
        (by omega) (by omega) (s:=sigma r a p) (t:=sigma r b q) (congrArg Prod.snd eq)
      exact Prod.ext (by omega) y
    · have k : q.1%2≠0 := fun e => h (same.mpr e)
      rw [vertical r a p h, vertical r b q k] at eq
      have y : r+p.2/2 = r+q.2/2 := congrArg Prod.snd eq
      have x : p.1=q.1 := readFlank pa.1 pa.2.1 qa.1 qa.2.1
        (by omega) (by omega) (s:=sigma r a p) (t:=sigma r b q) (congrArg Prod.fst eq)
      exact Prod.ext x (by omega)
  rw [point] at bp
  exact ⟨bp.symm.trans (sideBit hq), point⟩

private def near (r x y : Int) := gap x y r ∨ gap x y (r+1)

private theorem nearTurn {x y : Int} (h : near r x y) : near r y x := by
  rcases h with h|h
  · exact Or.inl (Or.symm h)
  · exact Or.inr (Or.symm h)

private theorem nearStep (r s : Int) {x y : Int} (even : x%2=0)
    (adj : x+1=y ∨ y+1=x) : near r (r+x/2) (flankCoord r y s) := by
  unfold near gap flankCoord
  split <;> omega

private theorem twoSteps (x : near r p.1 q.1) (y : near r p.2 q.2)
    (changeBit : (p.1+p.2)%2 ≠ (q.1+q.2)%2) : hop r p q := by
  unfold near at x y
  rcases x with x|x <;> rcases y with y|y
  · unfold gap at x y
    omega
  · exact Or.inl ⟨x,y⟩
  · exact Or.inr ⟨y,x⟩
  · unfold gap at x y
    omega

theorem side_hop (_hr : 3≤r) (hp : panels r a p) (hq : panels r a q)
    (d : diag p q) : hop r (side r a p) (side r a q) := by
  have color : ((side r a p).1+(side r a p).2)%2 ≠ ((side r a q).1+(side r a q).2)%2 := by
    have x := sideBit hp
    have y := sideBit hq
    have step := d.1
    omega
  have op := hp.2.2.2.2.2
  have oq := hq.2.2.2.2.2
  have step := d.1
  by_cases h : p.1%2=0
  · have k : q.1%2≠0 := by omega
    have w : q.2%2=0 := by omega
    refine twoSteps ?_ ?_ color
    · rw [horizontal r a p h, vertical r a q k]
      exact nearStep r (sigma r a q) h d.1
    · rw [horizontal r a p h, vertical r a q k]
      exact nearTurn (nearStep r (sigma r a p) w d.2.symm)
  · have k : q.1%2=0 := by omega
    have w : p.2%2=0 := by omega
    refine twoSteps ?_ ?_ color
    · rw [vertical r a p h, horizontal r a q k]
      exact nearTurn (nearStep r (sigma r a p) k d.1.symm)
    · rw [vertical r a p h, horizontal r a q k]
      exact nearStep r (sigma r a q) w d.2

private theorem exitGap (r x s : Int) (bit : 0≤s ∧ s≤1) :
    gap (flankCoord r x s) (r+(x/2+1-s)) (r+1) := by
  unfold gap flankCoord
  split <;> omega

theorem leave_hop (hr : 3≤r) (hp : panels r a p) (e : exitAt r a p q) :
    hop r (side r a p) (centre r q) := by
  have edge := e.1
  unfold boundary at edge
  have odd := hp.2.2.2.2.2
  have bit : 0≤sigma r a p ∧ sigma r a p≤1 := by unfold sigma; omega
  rw [← e.2]
  by_cases h : p.1%2=0
  · rw [horizontal r a p h]
    have endx : p.1=0 ∨ p.1=2*r := by omega
    simp only [leave, ite_eq_left h, centre, hop]
    exact Or.inl ⟨by unfold gap; omega, exitGap r p.2 _ bit⟩
  · rw [vertical r a p h]
    have endy : p.2=0 ∨ p.2=2*r := by omega
    simp only [leave, ite_eq_right h, centre, hop]
    exact Or.inr ⟨by unfold gap; omega, exitGap r p.1 _ bit⟩

end Thin.Gem
