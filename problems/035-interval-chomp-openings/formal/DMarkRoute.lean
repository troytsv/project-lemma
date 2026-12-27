import DMarkTruth
namespace Current.Lens
open Interval Watch
noncomputable section
variable {i j k n q u v w x y z h b g r : Nat} {P Q : Pos}

variable {l m : Script} {t : Nat} {o : Bool}

def length : Script → Nat
  | [] => 0
  | v::w => v.a.fresh.toNat + length w

def sound : Script → Nat → Nat
  | [],x => x
  | v::w,x => sound w (v.a.ring v.b x)

def mode (i j : Nat) (v : Letter) := if j<i then 2 else if i=j ∧ v.a.fresh=true then 1 else 0

def roll : Script → Nat → Nat → Nat → Nat
  | [],_,_,u => u
  | v::w,i,j,u => roll w (i+v.a.fresh.toNat) j (v.a.shift v.b (mode i j v) u)

def fixed (l : Script) := ∀ v∈l, ∀ b, v.a.par v.b b=b
def Pushed (t : Nat) (l : Script) (q : Nat) (o : Bool) (u i : Nat) :=
  sound l q=8 ∨ ∃ j, i≤j ∧ j<i+length l ∧ hop t o (roll l i j u)=1

theorem appendLen : length (l++m)=length l+length m := by
  induction l with
  | nil => simp [length]
  | cons v l ih => simp only [List.cons_append,length,ih,Nat.add_assoc]

theorem appendSound : sound (l++m) u=sound m (sound l u) := by
  induction l generalizing u with
  | nil => rfl
  | cons v l ih => rw [List.cons_append,sound,sound,ih]

theorem appendRoll : roll (l++m) i j u=roll m (i+length l) j (roll l i j u) := by
  induction l generalizing i u with
  | nil => rfl
  | cons v l ih => rw [List.cons_append,roll,roll,ih,length,Nat.add_assoc]

theorem past (h : j<i) : hop t o (roll l i j u)=finish t o l u := by
  induction l generalizing i u with
  | nil => rfl
  | cons v l ih =>
    rw [roll,show mode i j v=2 by simp [mode,h],finish]
    exact ih (by omega)

theorem before {v : Letter} (h : i≤j) (x : i<j ∨ v.a.fresh=false) :
    v.a.shift v.b (mode i j v) u=v.a.shift v.b 0 u := by
  rcases Nat.eq_or_lt_of_le h with rfl|k
  · have e:=x.resolve_left (Nat.lt_irrefl _)
    simp [mode,e]
  simp [mode,Nat.not_lt.mpr h,Nat.ne_of_lt k]

theorem route (h : fixed l) :
    root t l q o u ↔ Pushed t l q o u i := by
  induction l generalizing i q u with
  | nil => simp [root,Pushed,length,sound];intros;omega
  | cons v l ih =>
    have g := h v (by simp) o
    have z : fixed l := fun x y=>h x (by simp [y])
    rw [root,g,ih z (i:=i+v.a.fresh.toNat)]
    unfold Pushed
    rw [length,sound]
    constructor
    · rintro (⟨f,e⟩|e|⟨j,b,c,d⟩)
      · refine .inr ⟨i,Nat.le_refl _,by simp [f];omega,?_⟩
        rw [roll,show mode i i v=1 by simp [mode,f],past (by simp [f])]
        exact e
      · exact .inl e
      refine .inr ⟨j,by omega,by omega,?_⟩
      rw [roll,before (v:=v) (by omega) (by cases a : v.a.fresh <;> simp [a] at b ⊢ <;> omega)]
      exact d
    rintro (e|⟨j,b,c,d⟩)
    · exact .inr (.inl e)
    by_cases k : j=i ∧ v.a.fresh=true
    · obtain ⟨rfl,f⟩ := k
      rw [roll,show mode j j v=1 by simp [mode,f],past (by simp [f])] at d
      exact .inl ⟨f,d⟩
    have m : i+v.a.fresh.toNat≤j := by cases a : v.a.fresh <;> simp [a] at k ⊢ <;>omega
    rw [roll,before (v:=v) b (by cases a : v.a.fresh <;> simp [a] at k ⊢ <;>omega)] at d
    exact .inr (.inr ⟨j,m,by omega,d⟩)
#print axioms route
end
end Current.Lens

