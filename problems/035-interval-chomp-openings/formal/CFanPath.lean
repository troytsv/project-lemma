import CFanAim
namespace Current.Fan
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}

abbrev Pool := Mode → List Nat
def Lead.tick (b : Lead) := fstSeq true b.e0 b.r0 true b.e1 b.r1 true b.e2 b.r2 3

def initTest (g : Pool) :=
  modes.all fun s => (starts s).all fun b => (g s).contains b.tick
def startAt (g : Pool) := ∀ a p P s, launch a p P s →
  fstSeq (present P (a-3)) (present P (2*a-3)) (present P (p+1))
    (present P (a-3+1)) (present P (2*a-3+1)) (present P (p+1+1))
    (present P (a-3+2)) (present P (2*a-3+2)) (present P (p+1+2)) 3 ∈ g s

theorem checkedStart {g} (h : initTest g=true) : startAt g := by
  rintro a p P s ⟨w₀,w₁,w₂,v⟩
  rw [present_iff.mpr w₀,present_iff.mpr w₁,present_iff.mpr w₂]
  have k := List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp h _ (modeMem s)) _ v)
  simp only [Lead.tick] at k
  exact k

def tickTest (g d : Pool) (prep : Nat → Nat) (r : Frame) (head odd : Bool) :=
  modes.all fun s => (links head odd s).all fun o =>
    (g s).all fun v => (d o.2).contains (r.tick o.1 (prep v))

def StepAt (g d : Pool) (prep : Nat → Nat) (r : Frame) (head odd : Bool) :=
  ∀ s t b v, v∈g s → (b,t)∈links head odd s → r.tick b (prep v)∈d t

theorem checkedStep {g d prep r head odd} (h : tickTest g d prep r head odd=true) :
    StepAt g d prep r head odd := by
  intro s t b v u e
  exact List.contains_iff_mem.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp h _ (modeMem s)) _ e) _ u)

def stopTest (g : Pool) (t : Nat) :=
  modes.all fun s => (endings s).all fun o =>
    (g s).all fun v => hop A73 o.1 (hop t false v) == o.2.toNat

def StopAt (g : Pool) (t : Nat) :=
  ∀ s b r v, v∈g s → (b,r)∈endings s → hop A73 b (hop t false v) = r.toNat

theorem checkedStop {g t} (h : stopTest g t=true) : StopAt g t := by
  intro s b r v u e
  exact beq_iff_eq.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp h _ (modeMem s)) _ e) _ u)

end
end Current.Fan
