module

public import Proof.SquareNames

@[expose] public section

namespace Thin.Square

variable {r : ℕ} {u v w : Sq r}

private theorem enters (_hr : 3 ≤ r) (c : out v) (e : Leap r u v) : core u := by
  unfold out rim mid at c
  unfold core mid
  rcases e with ⟨x,y⟩ | ⟨x,y⟩ <;> unfold Gap at x y <;> omega

-- The two central coordinates lie on the same side of the outside coordinate.
private theorem axis {x y z i j : ℕ} (a : mid r x) (b : mid r z) (c : ¬ mid r y)
    (e : Gap x y i) (f : Gap y z j) :
    (i = j → x = z) ∧ (Gap i j 1 → Gap x z 1) := by
  unfold mid at a b c
  unfold Gap at e f ⊢
  omega

/-- Two distinct neighbours of a corner square are both central and
    diagonally adjacent. Reusing the same jump orientation would repeat one. -/
theorem corner_diagonal (hr : 3 ≤ r) (c : out v) (e : Leap r u v) (f : Leap r v w)
    (d : u ≠ w) :
    core u ∧ core w ∧ Gap u.1.val w.1.val 1 ∧ Gap u.2.val w.2.val 1 := by
  have cu := enters hr c e
  have cw := enters (u := w) hr c (by
    rcases f with ⟨a,b⟩ | ⟨a,b⟩
    · exact .inl ⟨Or.symm a,Or.symm b⟩
    exact .inr ⟨Or.symm a,Or.symm b⟩)
  refine ⟨cu,cw,?_⟩
  have row {i j : ℕ} (a : Gap u.1.val v.1.val i) (b : Gap v.1.val w.1.val j) :=
    axis cu.1 cw.1 (fun h => c (.inl h)) a b
  have col {i j : ℕ} (a : Gap u.2.val v.2.val i) (b : Gap v.2.val w.2.val j) :=
    axis cu.2 cw.2 (fun h => c (.inr h)) a b
  have avoid (x : u.1.val = w.1.val) (y : u.2.val = w.2.val) : False :=
    d (Prod.ext (Fin.ext x) (Fin.ext y))
  rcases e with ⟨a,b⟩ | ⟨a,b⟩ <;> rcases f with ⟨x,y⟩ | ⟨x,y⟩
  · exact False.elim (avoid ((row a x).1 rfl) ((col b y).1 rfl))
  · exact ⟨(row a x).2 (.inl rfl),(col b y).2 (.inr rfl)⟩
  · exact ⟨(row a x).2 (.inr rfl),(col b y).2 (.inl rfl)⟩
  exact False.elim (avoid ((row a x).1 rfl) ((col b y).1 rfl))

theorem even_neighbors (hr : 3 ≤ r) (he : r%2 = 0) (c : out v) (od : shade v = 1)
    (e : Leap r u v) (f : Leap r v w) (d : u ≠ w) : u ∈ dark r ∨ w ∈ dark r := by
  obtain ⟨cu,cw,dx,_⟩ := corner_diagonal hr c e f d
  have du : shade u = 0 := by have := shade_flip u v e; omega
  have dw : shade w = 0 := by have := shade_flip v w f; omega
  unfold shade at du dw
  unfold Gap at dx
  unfold core mid at cu cw
  simp only [dark,mem_select]
  by_cases h : u.1.val%2 = 1
  · exact .inl ⟨cu,by omega,by omega⟩
  exact .inr ⟨cw,by omega,by omega⟩

/-- For odd r the central interval has local pairs (0,1), (2,3), and so on.
    Clipping gives a total map on the board even away from the interval. -/
def mateCoord (r x : ℕ) : ℕ := min (if (x-r)%2 = 0 then x+1 else x-1) (3*r)

def mate (p : Sq r) : Sq r :=
  (⟨mateCoord r p.1.val,by unfold mateCoord; omega⟩,
   ⟨mateCoord r p.2.val,by unfold mateCoord; omega⟩)

private theorem fold_axis {x y : ℕ} (a : mid r x) (b : mid r y) (d : Gap x y 1) :
    r-1 ≤ fold r (x-r) + fold r (y-r) ∧
    (fold r (x-r) + fold r (y-r) = r-1 →
      y = mateCoord r x ∧ x = mateCoord r y) := by
  unfold mid at a b
  unfold Gap at d
  unfold fold mateCoord
  split_ifs <;> omega

private theorem balanced {x y z t m : ℕ} (a : x+y ≤ m) (b : z+t ≤ m)
    (p : m ≤ x+z) (q : m ≤ y+t) :
    x+y = m ∧ z+t = m ∧ x+z = m ∧ y+t = m := by omega

/-- If neither neighbour has high sum, both coordinate inequalities are
    equalities. The endpoint with even local first coordinate is on the seam. -/
theorem odd_neighbors (hr : 3 ≤ r) (ho : r%2 = 1) (c : out v)
    (e : Leap r u v) (f : Leap r v w) (d : u ≠ w) :
    u ∈ high r ∨ w ∈ high r ∨ (u ∈ seam r ∧ w = mate u) ∨ (w ∈ seam r ∧ u = mate w) := by
  obtain ⟨cu,cw,dx,dy⟩ := corner_diagonal hr c e f d
  by_cases hu : u ∈ high r
  · exact .inl hu
  right
  by_cases hw : w ∈ high r
  · exact .inl hw
  right
  simp only [high,mem_select] at hu hw
  have lowU : sum u ≤ r-1 := Nat.le_of_not_lt (fun h => hu ⟨cu,h⟩)
  have lowW : sum w ≤ r-1 := Nat.le_of_not_lt (fun h => hw ⟨cw,h⟩)
  unfold sum at lowU lowW
  have x := fold_axis cu.1 cw.1 dx
  have y := fold_axis cu.2 cw.2 dy
  obtain ⟨a,b,i,j⟩ := balanced lowU lowW x.1 y.1
  obtain ⟨xw,xu⟩ := x.2 i
  obtain ⟨yw,yu⟩ := y.2 j
  have lu := cu.1.1
  have lw := cw.1.1
  unfold Gap at dx
  simp only [seam,mem_select]
  by_cases h : u.1.val%2 = 1
  · left
    refine ⟨⟨cu,a,by omega⟩,?_⟩
    apply Prod.ext <;> apply Fin.ext
    · exact xw
    exact yw
  right
  refine ⟨⟨cw,b,by omega⟩,?_⟩
  apply Prod.ext <;> apply Fin.ext
  · exact xu
  exact yu

end Thin.Square
