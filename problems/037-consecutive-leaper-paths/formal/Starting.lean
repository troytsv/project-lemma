/-
A fixed colour for the first square costs one visit on just the
even-step square, for starting colour zero. Columns and rows start
at zero. A particular first square is not being prescribed.
-/
module

public import ForcedCorners

@[expose] public section
namespace Thin
open Zebra

variable {r n m a : ℕ} {f : Fin m → Cell (3*r+1) n}

def startAt (r n a m : ℕ) :=
  ∃ f : Fin m → Cell (3*r+1) n, IsPath (Leap r) f ∧ ∃ i, i.val=0 ∧ shade (f i)=a

/-- There are (r+1)n disjoint pairs of vertically adjacent board squares.
    Each offers a square of either colour, whereas each pair of consecutive
    visits at positions 2j and 2j+1 can use only one of a given colour. -/
theorem vacant_shade (hr : 3≤r) (ha : a<2) (p : IsPath (Leap r) f)
    (eq : m+2=2*(r+1)*n) :
    ∃ x, shade x=a ∧ ∀ i, f i≠x := by
  by_contra no
  let X := Fin (r+1) × Fin n
  let cell (t : X) : Cell (3*r+1) n :=
    (⟨2*t.1.val+(t.2.val+a)%2,by omega⟩,t.2)
  have color (t : X) : shade (cell t)=a := by dsimp only [cell,shade];omega
  have inj : Function.Injective cell := by
    intro u v e
    have y := congrArg (fun z => z.1.val) e
    have z : u.2=v.2 := congrArg (fun z : Cell (3*r+1) n => z.2) e
    dsimp only [cell] at y
    rw [z] at y
    exact Prod.ext (Fin.ext (by omega)) z
  have all (t : X) : ∃ i, f i=cell t := by
    by_contra none
    exact no ⟨cell t,color t,fun i e => none ⟨i,e⟩⟩
  choose visit e using all
  let pair (t : X) : Fin (m/2) := ⟨(visit t).val/2,by rw [Nat.mul_assoc] at eq;omega⟩
  have bad (u v : X) (h : (visit v).val=(visit u).val+1) : False := by
    have d := shade_flip _ _ (p.2 _ _ h)
    rw [e,e,color,color] at d
    omega
  have j : Function.Injective pair := by
    intro u v t
    have g : (visit u).val/2=(visit v).val/2 := congrArg Fin.val t
    have n₁ : (visit v).val ≠ (visit u).val+1 := bad u v
    have n₂ : (visit u).val ≠ (visit v).val+1 := bad v u
    have k : visit u=visit v := Fin.ext (by omega)
    exact inj ((e u).symm.trans ((congrArg f k).trans (e v)))
  have small := Fintype.card_le_of_injective pair j
  dsimp only [X] at small
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at small
  rw [Nat.mul_assoc] at eq
  omega

theorem choose_start (hr : 3≤r) (hn : 3*r+1<n) (ha : a<2) :
    startAt r n a (2*(r+1)*n-1) := by
  obtain ⟨f,p,c⟩ := rectangle_cycle hr hn
  have big := c.1
  obtain ⟨x,g,w⟩ := vacant_shade hr ha p (by omega)
  obtain ⟨t,b,k,_⟩ := cycle_gain_from hr hn.le p c (by omega) x w
  rw [show 2*(r+1)*n-1=2*(r+1)*n-2+1 by omega]
  exact ⟨t,b,0,rfl,by rw [k,g]⟩

theorem either_start (ha : a<2) (p : IsPath (Leap r) f)
    (long : 0<m) (even : m%2=0) : startAt r n a m := by
  let b : Fin m := ⟨0,long⟩
  let e : Fin m := ⟨m-1,by omega⟩
  let j : Fin m := ⟨m-2,by omega⟩
  have same := tone_index p b j (by dsimp [b,j];omega)
  have opp := shade_flip _ _ (p.2 j e (by dsimp only [j,e];omega))
  by_cases h : shade (f b)=a
  · exact ⟨f,p,b,rfl,h⟩
  have w : shade (f e)=a := by unfold tone at same; unfold shade at *;omega
  let rev (i : Fin m) : Fin m := ⟨m-1-i.val,by omega⟩
  have inj : Function.Injective rev := by
    intro u v t
    have y : m-1-u.val=m-1-v.val := congrArg Fin.val t
    exact Fin.ext (by omega)
  refine ⟨f ∘ rev,⟨p.1.comp inj,?_⟩,b,rfl,w⟩
  intro i k h
  exact Loss.backwards (p.2 (rev k) (rev i) (by dsimp only [rev];omega))

/-- Fix only the starting colour. This includes the exceptional widths
    with one or two extra columns even when the optimum is odd. -/
theorem starting_color (hr : 3≤r) (hn : 3*r+1≤n) (ha : a<2) :
    attainedMax (startAt r n a)
      (if n=3*r+1 ∧ r%2=0 ∧ a=0 then pathLength r n-1 else pathLength r n) := by
  split
  · next h =>
    obtain ⟨rfl,e,rfl⟩ := h
    exact Square.start_even hr e
  next no =>
    obtain ⟨⟨f,p⟩,hi⟩ := (uniform hr hn).1.1
    refine ⟨?_,fun _ ⟨v,q,_⟩ => hi _ ⟨v,q⟩⟩
    rcases hn.eq_or_lt with eq|wide
    · subst n
      have long : 5≤pathLength r (3*r+1) :=
        (square_values hr).1.symm ▸ Square.nontrivial hr false
      by_cases e : r%2=0
      · let b : Fin (pathLength r (3*r+1)) := ⟨0,by omega⟩
        have h := (Square.forced_ends hr p rfl b (.inl rfl)).2.2 e
        exact ⟨f,p,b,rfl,h.trans (by omega)⟩
      apply either_start ha p (by omega)
      have d := Nat.mul_le_mul_right (3*r+1) (show 2≤2*(r+1) by omega)
      simp only [pathLength,ite_true,ite_eq_left (show r%2=1 by omega),Nat.mul_assoc]
      rw [Nat.mul_assoc] at d
      omega
    have cases := (rect_values wide).1
    unfold rectanglePath at cases
    split at cases
    · apply either_start ha p
      · rw [cases];exact Nat.mul_pos (by omega) (by omega)
      rw [cases,Nat.mul_assoc];omega
    rw [cases]
    exact choose_start hr wide ha

theorem eventual_cycle (hr : 3≤r) {w : ℕ} :
    (∀ n, w≤n → ClosedAt r (3*r+1) n (2*(r+1)*n-2)) ↔ 3*r+2≤w := by
  constructor
  · intro h
    by_contra e
    have := (cycle_threshold hr (le_refl (3*r+1))).mp (h _ (by omega))
    omega
  exact fun h n b => rectangle_cycle hr (by omega)

end Thin
