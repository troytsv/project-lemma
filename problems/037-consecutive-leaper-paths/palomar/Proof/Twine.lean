/-
Index the column zigzags forwards and the row zigzags backwards.
At each stage the two new diagonals extend opposite ends of the same
path. This avoids having to infer connectedness from a local degree test.
-/
module

public import Proof.Lines
public import Proof.Concentric

@[expose] public section
namespace Thin.Gem.Twine
open ThinWrap

variable {r i : Int} {U : Mask}

def bed (r i : Int) : Mask := fun p => matrix r p ∧
  (((p.1+p.2)%2=1 ∧ r-1-2*i≤p.1) ∨ ((p.1+p.2)%2=0 ∧ p.2≤2*i+1))

def rim (r i : Int) : Mask := fun p => site r p ∧
  ((0<i ∧ -1≤p.2-p.1 ∧ p.2-p.1≤4*i+1) ∨ 2*r+1-4*i≤p.1-p.2)

def plies (r i : Int) (U : Mask) : Wing := extend (sector 0 U) (sector 1 (rim r i))

def crossed (r i : Int) (U : Mask) := Arc r (bed r i) (plies r i U)
  (.base (r,2*i+1)) (.base (r-1-2*i,r))

private theorem twine_step (ho : r%2=1) :
    exitAt r 1 (top (2*i+1)) (r,2*i+1) ∧
    exitAt r 1 (far r (2*i+1)) (r-2*(i+1),0) ∧
    exitAt r 1 (top (r-2-2*i)).swap (r-1-2*i,r) ∧
    exitAt r 1 (far r (r-2-2*i)).swap (0,2*(i+1)) := by
  refine ⟨⟨.inl rfl,?_⟩,⟨.inr (.inr (.inr rfl)),?_⟩,
    ⟨.inr (.inr (.inl rfl)),?_⟩,⟨.inr (.inl rfl),?_⟩⟩
  all_goals
    unfold leave
    split <;> simp only [top,far,Prod.swap,sigma,Prod.mk.injEq] at * <;> (first | omega | simp <;> omega)

private theorem nextFirst (lo : 0≤i) (hi : 2*(i+1)<r) :
    free (plies r i U) (tilted r 1 (2*i+1) true) := by
  intro a p b h
  have j := h.1
  have z := h.2
  rcases b with b|b
  · have := b.1; omega
  have := b.2
  simp only [strip,facet,band,rim] at z this
  omega

private theorem nextLast (lo : 0≤i) (hi : 2*(i+1)<r) :
    free (extend (plies r i U) (tilted r 1 (2*i+1) true)) (axial r 1 (r-2-2*i)) := by
  intro a p b h
  have j := h.1
  have z := h.2
  simp only [crossStrip,facet,Prod.swap] at z
  rcases b with (b|b)|b
  · have := b.1;omega
  · have := b.2
    unfold rim at this
    omega
  have := b.2
  simp only [strip,facet,band] at this
  omega

private theorem nextRim (lo : 0≤i) (hi : 2*(i+1)<r) (a : Int) (p : V) :
    extend (extend (plies r i U) (tilted r 1 (2*i+1) true))
      (axial r 1 (r-2-2*i)) a p ↔ plies r (i+1) U a p := by
  by_cases b : a=1
  · subst a
    simp only [plies,extend,sector,tilted,axial,show ¬(1:Int)=0 by decide,true_and,
      false_and,false_or,strip,facet,band,crossStrip,rim,Prod.swap,site]
    omega
  simp [plies,extend,sector,tilted,axial,b]

theorem advance (hr : 3≤r) (ho : r%2=1) (lo : 0≤i) (hi : 2*(i+1)<r)
    (start : crossed r i U) : crossed r (i+1) U := by
  obtain ⟨u,v,w,z⟩ := twine_step (i:=i) ho
  unfold crossed at start ⊢
  have L := odd_L hr ho (by omega : 0≤i+1) hi
  have H := odd_H hr ho (by omega : 0≤i+1) hi
  have J := start.reverse.glue (slope (t:=2*i+1) 1 true hr (by omega) (by omega))
    u (fun _ _ g => g) (nextFirst lo hi)
  have K := J.glue L v (by
    intro p b h
    simp only [either,bed,blanks,oLow,or_false] at b h
    omega) (fun _ _ _ g => g)
  have R := K.reverse.glue (crossSlope (r:=r) (t:=r-2-2*i) 1 (by omega) (by omega))
    w (fun _ _ g => g) (by
      intro a p b h; exact nextLast lo hi a p (b.resolve_right (fun g => g)) h)
  have S := R.glue H z (by
    intro p b h
    simp only [either,bed,blanks,oLow,oHigh,or_false] at b h
    omega) (fun _ _ _ g => g)
  refine S.reverse.change ?_ ?_ rfl rfl
  · intro p
    simp only [either,bed,blanks,oLow,oHigh,or_false,matrix]
    omega
  intro a p
  simp only [extend,absent,or_false]
  exact nextRim lo hi a p

theorem initial (hr : 3≤r) (ho : r%2=1)
    (G : Peel.Rope U (0,1) (1,2*r)) : crossed r 0 U := by
  have L := odd_L hr ho (i:=0) (by decide) (by omega)
  have H := odd_H hr ho (i:=0) (by decide) (by omega)
  have f : exitAt r 0 (1,2*r) (0,2*0) := by
    refine ⟨.inr (.inr (.inr rfl)),?_⟩
    rw [leave,ite_eq_right (by omega)]
    apply Prod.ext <;> simp only [sigma] <;> omega
  have d : exitAt r 0 (0,1) (r-2*0,0) := by
    refine ⟨.inl rfl,?_⟩
    rw [leave,ite_eq_left (by decide)]
    apply Prod.ext <;> simp only [sigma] <;> omega
  have K := H.reverse.glue (portArc r 0 G.reverse) f
    (fun _ _ g => g) (fun _ _ g _ => g)
  have D := K.glue L d (by
    intro p b h
    simp only [either,blanks,oLow,oHigh,or_false] at b h
    omega) (fun _ _ _ g => g)
  refine D.change ?_ ?_ rfl rfl
  · intro p
    simp only [either,bed,blanks,oLow,oHigh,or_false,matrix]
    omega
  intro a p
  have no : ¬rim r 0 p := by unfold rim site;omega
  simp [plies,extend,absent,sector,no]

theorem advance_all {i : Int} (hr : 3≤r) (ho : r%2=1) (G : Peel.Rope U (0,1) (1,2*r))
    (lo : 0≤i) (hi : 2*i<r) : crossed r i U := by
  by_cases e : i=0
  · subst i; exact initial hr ho G
  have h := advance hr ho (i:=i-1) (by omega) (by omega)
    (advance_all (i:=i-1) hr ho G (by omega) (by omega))
  rwa [Int.sub_add_cancel] at h
termination_by i.toNat
decreasing_by omega

theorem traverse (hr : 3≤r) (ho : r%2=1) (G : Peel.Rope U (0,1) (1,2*r)) :
    Arc r (matrix r) (extend (sector 0 U) (sector 1 (site r)))
      (.base (r,r)) (.base (0,r)) := by
  have D := advance_all hr ho G (i:=r/2) (by omega) (by omega)
  unfold crossed at D
  refine D.change ?_ ?_ ?_ ?_
  · intro p;unfold bed matrix;omega
  · intro a p
    have e : rim r (r/2) p ↔ site r p := by unfold rim site;omega
    simp only [plies,extend,sector,e]
  · apply congrArg Node.base; apply Prod.ext <;> omega
  apply congrArg Node.base; apply Prod.ext <;> omega

end Thin.Gem.Twine
