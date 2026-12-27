import EightQuietLastAccept
namespace Interval.Eight.Last
noncomputable section
open Quiet Cube
set_option maxHeartbeats 2900000
set_option maxRecDepth 18000
variable {a m n i j b d h l t w x y z r K W g u v : Nat} {P Q:Board} {B:Data} {J:Mark}

def wideOk (g u v:Nat) := (g=3 ∧ ((u%16=7 ∧ (v=7 ∨ v=15)) ∨ (u%16=13 ∧ v=3))) ∨
    (g=4 ∧ u%4=1 ∧ (v=1 ∨ v=3))
def wideWin (g u v:Nat) := g=4 ∧ (u=9 ∨ u=17 ∨ u=29) ∧ v=3

instance (g u v:Nat) : Decidable (wideOk g u v) := by unfold wideOk;infer_instance
instance (g u v:Nat) : Decidable (wideWin g u v) := by unfold wideWin;infer_instance

def improved (B:Data) (g W K n m w:Nat) :=
  (g==4 && m==1151) || (!banner B m && Jet.every (fun i=> !hot W m i) 6 &&
   Jet.every (route B m) 8 && Jet.every (fun i=>
    (i != 19 && !m.testBit i) || (g==4 && strike m i==1149) ||
    response B W K n (strike m i) ((w>>>(14*i))%16384) false) 20)

def Alt (B:Data) (g W K n:Nat) : Prop :=
  ∀ i,i<n → ∃ w,improved B g W K n (key K i) w

theorem acceptAlt (R:Nat)
    (q:Jet.every (fun i=>improved B g W K n (key K i) (R>>>(280*i))) n) : Alt B g W K n := by
  intro i l;have :=Jet.get q l;exact ⟨_,this⟩

def wideEntry (B:Data) (g W K n M u i:Nat) : Prop :=
  let v:=2^(i+1)-1
  let w:=(M >>> (14*(4*u+i)))%16384
  wideOk g u v → if wideWin g u v then find K n (init u v) w=true
    else response B W K n (init u v) w true=true
instance (B:Data) (g W K n M u i:Nat) : Decidable (wideEntry B g W K n M u i) := by
  unfold wideEntry;dsimp only;infer_instance

def Wide (B:Data) (g W K n:Nat) : Prop :=
  ∀ u v,u<64 → wideOk g u v →
    (wideWin g u v ∧ Known K n (init u v)) ∨
    (¬wideWin g u v ∧ ∃ w,response B W K n (init u v) w true)

theorem widen (M:Nat) (h:∀ u:Fin 64,∀ i:Fin 4,wideEntry B g W K n M u.val i.val) :
    Wide B g W K n := by
  intro u v l t
  obtain ⟨i,f⟩ : ∃ i:Fin 4,2^(i.val+1)-1=v:=by
    have p:v=1∨v=3∨v=7∨v=15:=by unfold wideOk at t;omega
    rcases p with rfl|rfl|rfl|rfl
    · exact ⟨0,rfl⟩
    · exact ⟨1,rfl⟩
    · exact ⟨2,rfl⟩
    exact ⟨3,rfl⟩
  have r:=h ⟨u,l⟩ i
  simp only [wideEntry,f] at r
  have w:=r t
  split at w
  · exact .inl ⟨by assumption,found w⟩
  exact .inr ⟨by assumption,_,w⟩

end
end Interval.Eight.Last
