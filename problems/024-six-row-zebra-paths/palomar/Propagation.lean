module

public import Saturation

@[expose] public section

namespace Narrow
open Zebra
variable {f : I → V} {x y z u v b : V}

noncomputable def idx (f : I → V) (x : V) := (Function.invFun f x).val

theorem pos (p : IsPath Move f) (i : I) : idx f (f i)=i.val := by
  unfold idx
  rw [Function.leftInverse_invFun p.1 i]

theorem apart (p : IsPath Move f) (e : Link f x y) :
    idx f x + 1 = idx f y ∨ idx f y + 1 = idx f x := by
  obtain ⟨i,j,rfl,rfl,d⟩ := e
  rwa [pos p,pos p]

theorem distinct (p : IsPath Move f) (e : Link f x y) (g : Link f x z) (ne : y≠z) :
    idx f y ≠ idx f z := by
  obtain ⟨_,i,_,rfl,_⟩ := e
  obtain ⟨_,j,_,rfl,_⟩ := g
  rw [pos p,pos p]
  exact fun h => ne (congrArg f (Fin.ext h))

theorem exclude (p : IsPath Move f) (e : Link f y u) (g : Link f y v)
    (ne : u≠v ∧ u≠x ∧ v≠x) : ¬Link f x y := by
  intro d
  have := distinct p e g ne.1
  have := distinct p e d.rev ne.2.1
  have := distinct p g d.rev ne.2.2
  have := apart p e
  have := apart p g
  have := apart p d
  omega

theorem force (p : IsPath Move f) (full : Full f x)
    (only : ∀ w, Move x w → Link f x w → w=y ∨ w=z) :
    Link f x y ∧ Link f x z := by
  obtain ⟨u,v,e,g,d⟩ := full
  rcases only u (e.valid p) e with rfl|rfl <;>
    rcases only v (g.valid p) g with rfl|rfl <;> simp_all

theorem endpoints (p : IsPath Move f) : Six.color (f 0) = Six.color (f 74) := by
  have parity (i : ℕ) (hi : i < 75) :
      if i%2 = 0 then Six.color (f ⟨i,hi⟩) = Six.color (f 0)
      else Six.color (f ⟨i,hi⟩) + Six.color (f 0) = 1 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have prev : i < 75 := by omega
      have step := (Six.edges _ _ (p.2 ⟨i,prev⟩ ⟨i+1,hi⟩ rfl)).2
      specialize ih prev
      split_ifs at ih ⊢ <;> omega
  exact (show Six.color (f 74) = Six.color (f 0) from parity 74 (by decide)).symm

theorem internal (p : IsPath Move f) (e : Link f x y) (c : Six.color (f 0) ≠ Six.color x) :
    Full f x := by
  obtain ⟨i,_,rfl,_⟩ := e
  have l : i.val ≠ 0 := fun h => c (congrArg (fun k => Six.color (f k)) (show 0=i from Fin.ext h.symm))
  have r : i.val ≠ 74 := fun h => c ((endpoints p).trans (congrArg (fun k => Six.color (f k)) (show 74=i from Fin.ext h.symm)))
  let j : I := ⟨i.val-1,by omega⟩
  let k : I := ⟨i.val+1,by omega⟩
  exact ⟨f j,f k,⟨i,j,rfl,rfl,.inr (by unfold j; simp; omega)⟩,⟨i,k,rfl,rfl,.inl rfl⟩,
    fun h => by have eq : i.val-1=i.val+1 := congrArg (@Fin.val 75) (p.1 h); omega⟩

noncomputable def index (f : I → V) (r : Bool) (x : V) :=
  if r then (idx f x : ℤ) else -(idx f x : ℤ)

theorem start (p : IsPath Move f) (e : Link f x y) :
    ∃ r, index f r x < index f r y ∧ index f r x < index f r y := by
  rcases apart p e with h|h
  · exact ⟨true,by simp [index]; omega⟩
  · exact ⟨false,by simp [index]; omega⟩

theorem advance (p : IsPath Move f) (e : Link f x y) (g : Link f y z) (n : x ≠ z)
    {r : Bool} (lt : index f r b < index f r y ∧ index f r x < index f r y) :
    index f r b < index f r z ∧ index f r y < index f r z := by
  have := apart p e
  have := apart p g
  have := distinct p e.rev g n
  have t : index f r y < index f r z := by
    cases r <;> simp only [index,Bool.false_eq_true,ite_false,ite_true] at lt ⊢ <;> omega
  exact ⟨lt_trans lt.1 t,t⟩
end Narrow
