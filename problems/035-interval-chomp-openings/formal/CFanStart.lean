import CFanRead
namespace Current.Fan
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}

theorem popAdd (P : Pos) (h : x≤y) : pop P x (y+1)=pop P x y+bit P y := by
  rw [pop,ite_eq_left h]

theorem popSelf (P : Pos) (x : Nat) : pop P x x=0 :=
  pop0 (by intro y l h; omega)

theorem popPair (P : Pos) (h : 3≤a) :
    pop P (a-3) (a-1) = bit P (a-3) + bit P (a-3+1) := by
  rw [show a-1=a-3+1+1 by omega,popAdd _ (by omega),popAdd _ (by omega),
    popSelf,Nat.zero_add]

theorem beginClean (v : Legal a p P) : (init9 a p P).hit=false := by
  have := v.low; have := v.wide
  have w {i j : Nat} (e : P (2*a-3+i)) (u : j≤i) (l : i<3) : P (a-3+j) :=
    v.closed _ _ (by unfold ground; omega) e (by unfold D; omega)
  have r {i j : Nat} (e : P (2*a-3+i)) (u : i≤j) (l : j<3) : P (p+1+j) :=
    v.closed _ _ (by unfold ground; omega) e (by unfold D; omega)
  have w₀ := fun e => w (i:=0) (j:=0) e (by decide) (by decide)
  have r₀ := fun e => r (i:=0) (j:=0) e (by decide) (by decide)
  have p₁ := fun e => w (i:=1) (j:=0) e (by decide) (by decide)
  have q₁ := fun e => w (i:=1) (j:=1) e (by decide) (by decide)
  have p₂ := fun e => w (i:=2) (j:=0) e (by decide) (by decide)
  have q₂ := fun e => w (i:=2) (j:=1) e (by decide) (by decide)
  have k₂ := fun e => w (i:=2) (j:=2) e (by decide) (by decide)
  have a₁ := fun e => r (i:=0) (j:=1) e (by decide) (by decide)
  have b₁ := fun e => r (i:=1) (j:=1) e (by decide) (by decide)
  have a₂ := fun e => r (i:=0) (j:=2) e (by decide) (by decide)
  have b₂ := fun e => r (i:=1) (j:=2) e (by decide) (by decide)
  have c₂ := fun e => r (i:=2) (j:=2) e (by decide) (by decide)
  simp [init9,newState]
  grind only

theorem splitB {x y : Bool} : ((x && y)=false) ↔ x=false ∨ y=false := by cases x <;> cases y <;> decide

theorem beginRead (v : Legal a p P) : Reads a p 0 P (init9 a p P) := by
  have := v.wide
  constructor
  · simp [init9,newState]
    intro h
    rcases h with (h|h)|h
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h⟩
  · simp only [init9,newState,Bool.not_eq_true',splitB,absent_iff]
    rintro ((h|h)|h)
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h⟩
  · simp [init9,newState]
  · simp [init9,newState]
  · simp only [init9,newState,Bool.not_eq_true',splitB,absent_iff]
    rintro ((h|h)|h)
    · exact ⟨0,by decide,h⟩
    · exact ⟨1,by decide,h⟩
    · exact ⟨2,by decide,h⟩
  · rw [popPair P (by omega)]
    rcases digit P (a-3) with ⟨l,f⟩ | ⟨l,f⟩ <;>
      rcases digit P (a-3+1) with ⟨m,g⟩|⟨m,g⟩ <;>
        simp [init9,newState,l,m,present,f,g]
  · rw [show a-1=a-3+2 by omega,popSelf, Nat.zero_mod]
    rcases digit P (a-3+2) with ⟨m,g⟩|⟨m,g⟩ <;> simp [init9,newState,m,g]
  · simp [init9,newState,popSelf]
  rw [beginClean v]
  simp; intro t l h; omega

end
end Current.Fan
