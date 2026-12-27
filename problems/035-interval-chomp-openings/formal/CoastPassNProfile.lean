import CoastPassRows
namespace Current.Wide.Arch.CoastPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n b x y i j r t : Nat} {P : Pos}
set_option maxHeartbeats 900000

variable {m : Nat}

theorem marks (s : Size a c k n) (w : 3*n≤k+1) (f : Room a c (3*a) P)
    (hi : i<n)
    (q : ∀ z, z<a → (P (3*a+z) ↔ z≠i ∧ z≠j ∧ (z≠k+n ∨ P (3*a+(k+n)))))
    (u : i<t) (v : t≤n) (p : y=k ∨ y+1=k)
    (z : Nat) (zl : 1≤z) (zh : z≤n) :
    joint a k (board a c P (k+t) y) z=
      ⟨decide (z≠i ∧ z≠j),true,false,decide (z≠t)⟩ := by
  have :=s.sum;have :=s.offset;have :=s.big
  simp only [joint,Joint.mk.injEq,Nat.add_assoc]
  refine ⟨?_,?_,?_,?_⟩
  · apply Bool.eq_iff_iff.mpr
    rw [onB,decide_eq_true_eq,rowQ s _ _ _ (by omega) (by omega) (by omega) q]
    exact ⟨fun h=>⟨h.1,h.2.1⟩,fun h=>⟨h.1,h.2,.inl (by omega),by omega,by omega⟩⟩
  · rw [onB,rowD f _ _ _ (by omega)];omega
  · rw [offB,rowQ s _ _ _ (by omega) (by omega) (by omega) q]
    rintro ⟨_,_,_,_,z⟩;omega
  apply Bool.eq_iff_iff.mpr
  rw [onB,decide_eq_true_eq,rowD f _ _ _ (by omega)];omega

theorem penNorth {g : Nat → Joint} (m : Nat) (l : 3≤i) (e : i%2=1) (h : i<3+2*m+2)
    (d : g i=pair) (a₀ : g (3+2*m+2)=⟨false,true,false,false⟩)
    (other : ∀ j, 1≤j → j≤3+2*m+3 → j≠i → j≠3+2*m+2 → g j=first) :
    inside g right m (header m g 13)=1 := by
  rw [header,other _ (by omega) (by omega) (by omega) (by omega),a₀,
    other _ (by omega) (by omega) (by omega) (by omega)]
  exact oneGap m l e (by omega) (by decide +kernel) d
    fun j r z v=>other j r (by omega) v (by omega)
#print axioms penNorth
end
end Current.Wide.Arch.CoastPass
