import NearLineMiddleAnchorExtOps
namespace NearPass.Anchor
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Domino.punch (d : Domino P l r) (b : l+2≤i) (u : i<r) (e : i%2=l%2) :
    (P (i-1) ∧ pairs P l i) ∨ Domino P l (i-1) := by
  obtain ⟨x,h,q,w,a,g,t⟩ := d
  by_cases k : x<i
  · exact .inr ⟨x,h,by omega,w,a,g,t.sub (Nat.le_refl _) (by omega) rfl⟩
  by_cases p : P (i-1)
  · exact .inl ⟨p,a.sub (Nat.le_refl _) (by omega) rfl⟩
  have f := a (i-2) (by omega) (by omega) (by omega)
  rw [show i-2+1=i-1 by omega] at f
  exact .inr ⟨i-2,by omega,by omega,by omega,a.sub (Nat.le_refl _) (by omega) rfl,
    fun h => p (f.mp h),by intro j a b; omega⟩

theorem Domino.copy (d : Domino P l r) (e : r%2≠l%2)
    (w : ∀ i, l≤i → i<r → (Q i ↔ P i)) : Domino Q l r := by
  obtain ⟨x,h,q,k,a,g,t⟩ := d
  exact ⟨x,h,q,k,a.byEq k (fun i l u => w i l (by omega)),
    fun p => g ((w _ h q).mp p),t.byEq (by omega) (fun i l u => w i (by omega) u)⟩

theorem Domino.partner (d : Domino P l r) (e : r%2≠l%2) (b : l≤z) (u : z<r) (p : P z) :
    ∃ i, l≤i ∧ i+1<r ∧ P i ∧ P (i+1) ∧ (z=i ∨ z=i+1) ∧
      ∀ Q, (∀ j, l≤j → j<r → (Q j ↔ P j ∧ j≠i ∧ j≠i+1)) → Domino Q l r := by
  obtain ⟨x,h,q,k,a,g,t⟩ := d
  by_cases y : z<x
  · obtain ⟨i,v,w,n,s,o,j⟩ := a.mate p b y k
    refine ⟨_,v,by omega,s,o,j,?_⟩
    intro Q m
    exact ⟨x,h,q,k,a.drop k (fun j b u => m j b (by omega)) n,
      fun p => g ((m _ h q).mp p).1,t.byEq (by omega) (fun j b u =>
        (m _ (by omega) u).trans (and_iff_left ⟨by omega,by omega⟩))⟩
  have ne : z≠x := fun w => g (w ▸ p)
  obtain ⟨i,v,w,n,s,o,j⟩ := t.mate p (by omega) u (by omega)
  refine ⟨_,by omega,w,s,o,j,?_⟩
  intro Q m
  exact ⟨x,h,q,k,a.byEq k (fun j b u =>
    (m _ b (by omega)).trans (and_iff_left ⟨by omega,by omega⟩)),
    fun p => g ((m _ h q).mp p).1,t.drop (by omega) (fun j b u => m j (by omega) u) n⟩

end
end NearPass.Anchor
