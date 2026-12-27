import WBayMirror
namespace Current.Wide.Bay
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m e : Nat} {P Q : Pos} {l : List Ink}

open Lens

def headers (a : Nat) (P : Pos) : Script :=
  [⟨.neg 1 Fan.A0,Fan.present P (a-3+0)⟩,⟨.edge Fan.A1 Fan.A2,Fan.present P (2*a-3+0)⟩,
   ⟨.neg 1 Fan.A3,Fan.present P (a-3+1)⟩,⟨.edge Fan.A4 Fan.A5,Fan.present P (2*a-3+1)⟩,
   ⟨.neg 2 Fan.A6,Fan.present P (a-3+2)⟩,⟨.edge Fan.A7 Fan.A8,Fan.present P (2*a-3+2)⟩]

def chunk (a p : Nat) (P : Pos) (i x w e r f : Nat) : Script :=
  [⟨.middle x w,Fan.present P (a+i)⟩,⟨.head e r,Fan.present P (2*a+i)⟩,
   ⟨.foot f,Fan.present P (2*a-p-3+i)⟩]

def prior (a p : Nat) :=
  Fan.neg a p 0 Fan.A0 Fan.A1 Fan.A2 ++ Fan.neg a p 1 Fan.A3 Fan.A4 Fan.A5 ++
    Fan.neg a p 2 Fan.A6 Fan.A7 Fan.A8

theorem heads (s : Size a p n g) (P : Pos) :
    Lens.fixed (headers a P) ∧ Lens.length (headers a P)=0 ∧
    Lens.sound (headers a P) 0=Bell.state a 0 P ∧
    ∀ j, j<p → ∀ z, roll (headers a P) 0 j z=run (feed (preview a p P j)) (prior a p) z := by
  have := s.low;have := s.wide
  refine ⟨?_,rfl,?_,?_⟩
  · intro v m b
    simp [headers] at m
    rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> rfl
  · exact Bell.init (by omega) P
  intro j v z
  have r₀ := frontR (a:=a) (p:=p) P (x:=p+1+0) (by omega) (by omega) j
  have r₁ := frontR (a:=a) (p:=p) P (x:=p+1+1) (by omega) (by omega) j
  have r₂ := frontR (a:=a) (p:=p) P (x:=p+1+2) (by omega) (by omega) j
  have t := fun i (u:i<3)=>negSite s P v u
  have h₀:=t 0 (by decide);have h₁:=t 1 (by decide);have h₂:=t 2 (by decide)
  simp only [headers,roll,Action.shift,prior,List.cons_append,List.nil_append,Fan.neg,run]
  simp only [feed,Fan.tagW,Fan.tagE,Fan.tagR,↓reduceIte]
  unfold Fan.present at r₀ r₁ r₂ h₀ h₁ h₂ ⊢
  rw [r₀,r₁,r₂,h₀.1,h₀.2,h₁.1,h₁.2,h₂.1,h₂.2]
end
end Current.Wide.Bay

