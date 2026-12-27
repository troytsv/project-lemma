import CoastPassTwo
namespace Current.Wide.Arch.CoastPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n b x y i j r t : Nat} {P : Pos}
set_option maxHeartbeats 900000

variable {f : Nat → Joint} {m : Nat} {g : Nat → Slot}

theorem tailBoth (r : Nat) (h : t=8 ∨ t=17 ∨ t=9)
    (z : ∀ i, n<i → i≤n+(1+2*r) → g i=both) :
    outside n g r t = if t=9 then 13 else 11 := by
  induction r generalizing t with
  | zero =>
    rw [outside,z _ (by omega) (by omega)]
    rcases h with rfl|rfl|rfl <;> decide +kernel
  | succ r ih =>
    rw [outside,z _ (by omega) (by omega),z _ (by omega) (by omega),
      ih _ (fun i l u=>z i l (by omega))]
    all_goals rcases h with rfl|rfl|rfl <;> decide +kernel

theorem northEntry (r : Nat) (b : n+(1+2*r)=k)
    (l : 3*n≤k+1) (u : 10≤n) (p : y=k ∨ y+1=k)
    (z : ∀ i, n<i → i<y → g i=both)
    (d : g y=dark) (e : y<k → g k=lit) :
    outside n g r 3=if y=k then 13 else 11 := by
  cases r with
  | zero => omega
  | succ r =>
    rw [outside]
    by_cases t : y=k
    · rw [ite_eq_left t,show n+(1+2*r+2)=y by omega,d,z _ (by omega) (by omega),
        tailBoth r (by decide +kernel) (fun i a b=>z i a (by omega))]
      decide +kernel
    rw [ite_eq_right t,show n+(1+2*r+2)=k by omega,e (by omega),
      show n+(1+2*r+1)=y by omega,d,
      tailBoth r (by decide +kernel) (fun i a b=>z i a (by omega))]
    decide +kernel

def notch : Joint := ⟨true,true,false,false⟩

theorem readNorth (m : Nat) (l : 3≤i) (e : i%2=1) (u : i<t) (b : t≤3+2*m+3)
    (d : f i=pair) (a₀ : f t=notch)
    (other : ∀ j, 1≤j → j≤3+2*m+3 → j≠t → j≠i → j≠3+2*m+2 → f j=first)
    (edge : i<3+2*m+2 → t≠3+2*m+2 →
      ((f (3+2*m+2)=first ∧ ((t=3+2*m+3 ∧ x=13) ∨ (t<3+2*m+3 ∧ x=11))) ∨
       (f (3+2*m+2)=pair ∧ ((t=3+2*m+3 ∧ x=11) ∨ (t<3+2*m+3 ∧ x=13)))))
    (last : i=3+2*m+2 → x=13)
    (pen : t=3+2*m+2 → x=11) :
    inside f right m (header m f x)=1 := by
  rw [header]
  by_cases hi : i=3+2*m+2
  · rw [last hi,show 3+2*m+3=t by omega,a₀,←hi,d,
      other _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact constant (v:=first) (w:=first) (by decide +kernel) (by decide +kernel)
      (other _ (by omega) (by omega) (by omega) (by omega) (by omega))
      fun j l v=>other _ (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases ht : t=3+2*m+2
  · rw [pen ht,other _ (by omega) (by omega) (by omega) (by omega) (by omega),
      ←ht,a₀,other _ (by omega) (by omega) (by omega) (by omega) (by omega)]
    exact oneGap m l e (by omega) (by decide +kernel) d
      fun j r z v=>other j r (by omega) (by omega) v (by omega)
  have key:=edge (by omega) ht
  by_cases p : t=3+2*m+3
  · rw [←p,a₀,other (3+2*m+1) (by omega) (by omega) (by omega) (by omega) (by omega)]
    apply oneGap m l e (by omega) _ d
      (fun j r z v=>other j r (by omega) (by omega) v (by omega))
    rcases key with ⟨h,⟨_,rfl⟩|⟨w,_⟩⟩|⟨h,⟨_,rfl⟩|⟨w,_⟩⟩ <;> first | omega | rw [h]; decide +kernel
  rw [other (3+2*m+3) (by omega) (by omega) (by omega) (by omega) (by omega)]
  by_cases p₂ : t=3+2*m+1
  · rw [←p₂,a₀]
    apply oneGap m l e (by omega) _ d
      (fun j r z v=>other j r (by omega) (by omega) v (by omega))
    rcases key with ⟨h,⟨w,_⟩|⟨_,rfl⟩⟩|⟨h,⟨w,_⟩|⟨_,rfl⟩⟩ <;> first | omega | rw [h]; decide +kernel
  rw [other (3+2*m+1) (by omega) (by omega) (by omega) (by omega) (by omega)]
  apply twoGaps (v:=first) (accept:=fun s=>s=110) _ _ _ m l e u (by omega) _ d a₀
    (fun j r z v=>other j r (by omega) (by omega) v (by omega))
    (fun j r z=>other j (by omega) (by omega) (by omega) (by omega) (by omega))
  · rintro _ rfl;decide +kernel
  · rintro _ rfl _;decide +kernel
  · rintro _ rfl _;decide +kernel
  rcases key with ⟨h,⟨w,_⟩|⟨_,rfl⟩⟩|⟨h,⟨w,_⟩|⟨_,rfl⟩⟩ <;> first | omega | rw [h]; decide +kernel

#print axioms northEntry
#print axioms readNorth
end
end Current.Wide.Arch.CoastPass
