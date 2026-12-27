import MiddlePassToken
namespace MiddlePass.Table
open Interval Band
noncomputable section
variable {a c x y i j t : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

open Name Token
variable {n m : Name}


def Smaller (a c : Nat) (P : Board) :=
  ∀ {Q : Board} {m}, count Q (5*a-1)<count P (5*a-1) → State a c m Q →
    (Loss a c off Q ↔ rule m (tail a Q))

theorem one (s : Rim.Size a c) (v : State a c n P) (u : Smaller a c P)
    (t : Token) (g : (flags n).o=false) (l : live (flags n) t)
    (e : play (flags n) t=flags m) :
    goodAt a c off P (cell a c t) ↔ rule m (change (tail a P) t) := by
  have := s.width;have := s.offset
  have p := (v.panel.live t).mpr l
  have w := v.panel.play s t
  rw [e] at w
  have d := u (dropSize a c p _ (by have := v.roof _ p;omega)) w.state
  rw [v.panel.flip s t g] at d
  exact (and_iff_right p).trans d

theorem two (s : Rim.Size a c) (v : State a c n P) (u : Smaller a c P)
    (t r : Token) (g : (flags n).o=false) (l : live (flags n) t)
    (l' : live (play (flags n) t) r)
    (e : play (play (flags n) t) r=flags m)
    (w : rule m (change (change (tail a P) t) r)) :
    ¬goodAt a c off P (cell a c t) := by
  have := s.width;have := s.offset
  have p := (v.panel.live t).mpr l
  have z := v.panel.play s t
  have p' := (z.live r).mpr l'
  have d := z.play s r
  rw [e] at d
  have e₁ := dropSize a c p (5*a-1) (by have := v.roof _ p;omega)
  have e₂ := dropSize a c p' (5*a-1) (by have := v.roof _ p'.1;omega)
  have g' : (play (flags n) t).o=false := by cases t <;> exact g
  apply refute (y:=cell a c r)
  refine ⟨p',(u (Nat.lt_trans e₂ e₁) d.state).mpr ?_⟩
  rw [z.flip s r g',v.panel.flip s t g]
  exact w

def crossFail (a c : Nat) (n : Name) (P : Board) : Prop :=
  match n with
  | n49 => goodAt a c off P (3*a-3)
  | n51 => goodAt a c off P (3*a-2) ∨ goodAt a c off P (4*a-3)
  | n53 => goodAt a c off P (3*a-1) ∨ goodAt a c off P (4*a-3)
  | n83 => goodAt a c off P (4*a-2)
  | n115 => goodAt a c off P (3*a-2) ∨ goodAt a c off P (4*a-3) ∨ goodAt a c off P (4*a-2)
  | _ => False

theorem crossIff (s : Rim.Size a c) (v : State a c n P) (u : Smaller a c P) :
    crossFail a c n P ↔ cross n (tail a P) := by
  cases n <;> simp only [crossFail,cross,Bool.or_eq_true,Bool.false_eq_true]
  · exact one (m:=n16) s v u Z rfl rfl rfl
  · exact or_congr (one (m:=n49) s v u Y rfl rfl rfl) (one (m:=n19) s v u J rfl rfl rfl)
  · exact or_congr (one (m:=n49) s v u X rfl rfl rfl) (one (m:=n21) s v u J rfl rfl rfl)
  · exact one (m:=n19) s v u K rfl rfl rfl
  rw [or_assoc]
  exact or_congr (one (m:=n49) s v u Y rfl rfl rfl)
    (or_congr (one (m:=n83) s v u J rfl rfl rfl) (one (m:=n51) s v u K rfl rfl rfl))

theorem blocked (h : Loss a c off P) : ¬crossFail a c n P := by
  have k : ∀ x, ¬goodAt a c off P x := fun x v => (recursion.mp h).2 ⟨x,v⟩
  cases n <;> simp [crossFail,k]

#print axioms crossIff

end
end MiddlePass.Table
