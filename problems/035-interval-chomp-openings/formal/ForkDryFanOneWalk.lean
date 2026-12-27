import ForkDryFanOneRules
namespace Screen.DuoPass.FanFifth.DryOne
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y b t g d n z : Nat} {P Q F B : Board}
open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass

variable {J : Nat→Joint}

def state (k g d v t z:Nat) := code (stage g v t z) (pending k d z)

theorem small (b:Bool) : space b ≤ 1 := by cases b <;> decide

theorem arrives (s:Spec k m g d v t B) (l:3≤z) (o:z%2=1)
    (get : ∀ i, 2≤i → i≤z → J i∈glyphs ∧
       (space (J i).q=1 ↔ mark g v t B i) ∧ (space (J i).h=1 ↔ d=k+i)) :
    stride (J z) (J (z-1)) (state k g d v t z)=state k g d v t (z-2) ∧
    (z=3 → doneAt (J z) (J (z-1)) ⟨false,true,decide (pending k d 1=0),true⟩
       Profile.right (state k g d v t z)=1) := by
  obtain ⟨a,b,c⟩:=get z (by omega) (by omega)
  obtain ⟨x,y,w⟩:=get (z-1) (by omega) (by omega)
  obtain ⟨e,h⟩:=followRule s l o (small _) (small _) (small _) (small _) b y c w
  have q:=advance (stageOk _ _ _ _) (stageOk _ _ _ _) (pendingOk _ _ _) a x h
  unfold state;rw [e];refine ⟨q.1,?_⟩
  intro r;subst z
  exact q.2 (by have :=s.r;have :=s.l;unfold stage;repeat' first | split | omega)

theorem loop (s:Spec k m g d v t B) (r:Nat)
    (one:J 1=⟨false,true,decide (pending k d 1=0),true⟩)
    (get : ∀ i, 2≤i → i≤3+2*r → J i∈glyphs ∧
       (space (J i).q=1 ↔ mark g v t B i) ∧ (space (J i).h=1 ↔ d=k+i)) :
    CrestRead.inside J Profile.right r (state k g d v t (3+2*r))=1 := by
  induction r with
  | zero =>
    rw [CrestRead.inside,one]
    exact (arrives s (by omega) (by omega) get).2 rfl
  | succ r ih =>
    rw [CrestRead.inside]
    have q := (arrives s (by omega) (by omega) get).1
    rw [show 3+2*(r+1)-2=3+2*r by omega] at q
    exact q.symm ▸ ih (fun i l u=>get i l (by omega))

end
end Screen.DuoPass.FanFifth.DryOne

