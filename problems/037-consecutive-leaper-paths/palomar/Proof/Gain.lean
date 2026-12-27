/- An unused square can enter a tight cycle at a middle square.
   List the new square first, then read all entries of the rotated cycle. -/
module

public import Proof.Circuit
public import Proof.Rigidity

@[expose] public section

namespace Thin
open Zebra

/-- Cut before the specified visit and prepend a fresh vertex.
    The edge relation may even be directed. -/
theorem cycle_prepend {V : Type} {m : ℕ} {adj : V → V → Prop} {f : Fin m → V}
    (p : IsPath adj f) (c : Closes adj f) (s : Fin m) (x : V)
    (entry : adj x (f s)) (fresh : ∀ i, f i ≠ x) :
    ∃ g : Fin (m+1) → V, IsPath adj g ∧ g 0=x ∧
      ∀ v, (∃ j, g j=v) ↔ v=x ∨ ∃ i, f i=v := by
  have long := c.1
  let slot (i : Fin (m+1)) : Fin m :=
    ⟨Trace.offset m s.val (i.val-1),Trace.offset_lt s.isLt (by omega)⟩
  let g (i : Fin (m+1)) := if i.val=0 then x else f (slot i)
  have all (v : V) : (∃ j, g j=v) ↔ v=x ∨ ∃ i, f i=v := by
    constructor
    · rintro ⟨j,rfl⟩
      by_cases a : j.val=0
      · exact .inl (ite_eq_left a)
      exact .inr ⟨slot j,(ite_eq_right a).symm⟩
    rintro (rfl | ⟨i,rfl⟩)
    · exact ⟨0,ite_eq_left rfl⟩
    obtain ⟨u,h,e⟩ := Trace.read_surj s.isLt i.isLt false
    let j : Fin (m+1) := ⟨u+1,by omega⟩
    have eq : slot j=i := Fin.ext e
    exact ⟨j,(ite_eq_right (show j.val≠0 by dsimp [j];omega)).trans (congrArg f eq)⟩
  refine ⟨g,⟨?_,?_⟩,ite_eq_left rfl,all⟩
  · intro i j h
    dsimp only [g] at h
    split at h <;> split at h
    · exact Fin.ext (by omega)
    · exact (fresh (slot j) h.symm).elim
    · exact (fresh (slot i) h).elim
    have e := congrArg Fin.val (p.1 h)
    have u : i.val-1=j.val-1 :=
      Trace.read_inj s.isLt (by omega) (by omega) false e
    exact Fin.ext (by omega)
  intro i j e
  dsimp only [g]
  rw [ite_eq_right (show ¬j.val=0 by omega)]
  by_cases first : i.val=0
  · have start : slot j=s := by
      apply Fin.ext
      dsimp only [slot,Trace.offset]
      split <;> omega
    rw [ite_eq_left first,start]
    exact entry
  rw [ite_eq_right first]
  have step : (slot j).val=(slot i).val+1 ∨
      ((slot i).val+1=m ∧ (slot j).val=0) := by
    dsimp only [slot,Trace.offset]
    split_ifs <;> omega
  rcases step with h | ⟨last,zero⟩
  · exact p.2 _ _ h
  exact c.2 _ _ last zero

private theorem vacant {h n m : ℕ} (f : Fin m → Cell h n) (size : m<h*n) :
    ∃ x, ∀ i, f i ≠ x := by
  by_contra none
  have onto : Function.Surjective f := by
    intro x
    by_contra h
    exact none ⟨x,fun i e => h ⟨i,e⟩⟩
  have count := Fintype.card_le_of_surjective f onto
  rw [Fintype.card_prod,Fintype.card_fin,Fintype.card_fin,Fintype.card_fin] at count
  omega

private theorem enter_band {r n : ℕ} (hr : 3≤r) (hn : 3*r+1≤n)
    (x : Cell (3*r+1) n) (out : ¬ Middle x) :
    ∃ y : Cell (3*r+1) n, Middle y ∧ Leap r x y := by
  have row : ∃ k, r≤k ∧ k≤2*r ∧ Gap x.1.val k r := by
    unfold Middle at out
    by_cases top : x.1.val<r
    · exact ⟨x.1.val+r,by omega,by omega,.inl rfl⟩
    have b := x.1.isLt
    exact ⟨x.1.val-r,by omega,by omega,.inr (by omega)⟩
  have col : ∃ j, j<n ∧ Gap x.2.val j (r+1) := by
    by_cases right : x.2.val+(r+1)<n
    · exact ⟨_,right,.inl rfl⟩
    have b := x.2.isLt
    exact ⟨x.2.val-(r+1),by omega,.inr (by omega)⟩
  obtain ⟨k,lo,hi,vertical⟩ := row
  obtain ⟨j,w,horizontal⟩ := col
  exact ⟨(⟨k,by omega⟩,⟨j,w⟩),⟨lo,hi⟩,.inl ⟨vertical,horizontal⟩⟩

/-- Every square omitted by a tight cycle supplies a different starting
    square and a different visited set, retaining all of the cycle. -/
theorem cycle_gain_from {r n m : ℕ} {f : Fin m → Cell (3*r+1) n}
    (hr : 3≤r) (hn : 3*r+1≤n) (p : IsPath (Leap r) f) (cl : Closes (Leap r) f)
    (eq : m+2=2*(r+1)*n) (x : Cell (3*r+1) n) (miss : ∀ i, f i≠x) :
    ∃ g : Fin (m+1) → Cell (3*r+1) n, IsPath (Leap r) g ∧ g 0=x ∧
      ∀ v, (∃ j, g j=v) ↔ v=x ∨ ∃ i, f i=v := by
  have full := (closed_shape hr (by omega) p cl eq).1
  have out : ¬ Middle x := by
    intro h
    obtain ⟨i,e⟩ := full x h
    exact miss i e
  obtain ⟨y,hy,entry⟩ := enter_band hr hn x out
  obtain ⟨s,e⟩ := full y hy
  rw [← e] at entry
  exact cycle_prepend p cl s x entry miss

/-- A cycle attaining the closed bound yields a path one square longer. -/
theorem cycle_gain {r n : ℕ} (hr : 3≤r) (hn : 3*r+1≤n)
    (c : ClosedAt r (3*r+1) n (2*(r+1)*n-2)) :
    OpenAt r (3*r+1) n (2*(r+1)*n-1) := by
  obtain ⟨f,p,cl⟩ := c
  have long := cl.1
  have size : 2*(r+1)*n-2 < (3*r+1)*n := by
    have b := Nat.mul_le_mul_right n (show 2*(r+1)≤3*r+1 by omega)
    omega
  obtain ⟨x,miss⟩ := vacant f size
  obtain ⟨g,h,_⟩ := cycle_gain_from hr hn p cl (by omega) x miss
  rw [show 2*(r+1)*n-1=2*(r+1)*n-2+1 by omega]
  exact ⟨g,h⟩

end Thin
