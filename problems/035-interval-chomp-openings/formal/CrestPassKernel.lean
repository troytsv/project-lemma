import ArchCrestTail
namespace Current.Wide.Arch.CrestPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n r m i j x y s b : Nat} {P : Pos}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

def space (p : Bool) : Nat := (!p).toNat
def gap (u : Joint) := space u.q + space u.h

def glyphs : List Joint :=
  [⟨true,true,true,true⟩, ⟨true,true,false,true⟩,
   ⟨false,true,true,true⟩, ⟨false,true,false,true⟩]

def inner (z : Bool) : List (Nat × Nat) :=
  if z then
    [(193,0),(196,0),(198,0),(199,0),(216,0),(774,0),
     (195,1),(197,1),(200,1),(215,1),(216,2)]
  else
    [(175,0),(177,0),(178,0),(212,0),(214,0),(689,0),(692,0),(731,0),
     (176,1),(179,1),(206,1),(691,1),(730,1),(177,2)]

def cycleCheck (z : Bool) : Bool :=
  (inner z).all fun p => glyphs.all fun u => glyphs.all fun v =>
    if gap u + gap v ≤ p.2 then
      decide ((stride u v p.1,p.2-(gap u+gap v)) ∈ inner z)
    else true

def exitCheck (z : Bool) : Bool :=
  (inner z).all fun p => glyphs.all fun u => glyphs.all fun v =>
    glyphs.all fun w =>
      if !w.q && gap u + gap v + space w.h == p.2 then
        doneAt u v w ⟨true,true,z⟩ p.1 == 1
      else true

theorem cycles (z : Bool) : cycleCheck z = true := by
  cases z <;> decide +kernel

theorem exits (z : Bool) : exitCheck z = true := by
  cases z <;> decide +kernel

def slots : List Slot := [both,lit]
def lead : List (Nat × Nat) :=
  [(12,0),(10,1),(11,1),(3,2),(12,2),(18,2)]
def rim : List (Nat × Nat) := [(7,0),(15,1),(16,1),(7,2),(14,2)]

def moveCheck (p : Nat × Nat) : Bool :=
  slots.all fun u => slots.all fun v =>
    let d := p.2 + space u.q + space v.q
    if d ≤ 2 then decide ((shrink u v p.1,d) ∈ lead) else true

theorem advance : ((3,0)::lead).all moveCheck = true := by decide +kernel

theorem stop : (lead.all fun p => slots.all fun u =>
    if p.2 + space u.q ≤ 2 then decide ((beginAt u p.1,p.2+space u.q) ∈ rim)
    else true) = true := by decide +kernel

def headerCheck (p : Nat × Nat) : Bool :=
  glyphs.all fun u => glyphs.all fun v => glyphs.all fun w =>
    [1,3].all fun d =>
      let h := p.2 + space u.q + gap v + gap w
      if h ≤ d ∧ (p.2 ≠ 0 ∨ v.q = false) then
        decide ((openAt u v w p.1,d-h) ∈ inner u.h)
      else true

theorem heads : rim.all headerCheck = true := by decide +kernel

theorem firstCheck {u v w : Joint}
    (h : (s,b) ∈ rim) (hu : u ∈ glyphs) (hv : v ∈ glyphs) (hw : w ∈ glyphs)
    (d : b + space u.q + gap v + gap w + x ∈ ([1,3] : List Nat))
    (c : b ≠ 0 ∨ v.q = false) :
    (openAt u v w s,x) ∈ inner u.h := by
  have g := List.all_eq_true.mp heads _ h
  unfold headerCheck at g
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp g _ hu) _ hv) _ hw) _ d
  simp only [ite_eq_left (And.intro (Nat.le_add_right _ _) c), decide_eq_true_eq,
    Nat.add_sub_cancel_left] at t
  exact t

theorem strideCheck {u v : Joint} {z : Bool}
    (h : (s,x + (gap u + gap v)) ∈ inner z) (hu : u ∈ glyphs) (hv : v ∈ glyphs) :
    (stride u v s,x) ∈ inner z := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (cycles z) _ h) _ hu) _ hv
  simp only [ite_eq_left (Nat.le_add_left _ _),decide_eq_true_eq,Nat.add_sub_cancel] at t
  exact t

theorem finalCheck {u v w : Joint} {z : Bool}
    (h : (s,gap u + gap v + space w.h) ∈ inner z)
    (hu : u ∈ glyphs) (hv : v ∈ glyphs) (hw : w ∈ glyphs) (miss : w.q = false) :
    doneAt u v w ⟨true,true,z⟩ s = 1 := by
  have t := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (exits z) _ h) _ hu) _ hv) _ hw
  simpa only [miss,Bool.not_false,BEq.rfl,Bool.and_self,↓reduceIte,beq_iff_eq] using t

#print axioms firstCheck
#print axioms strideCheck
#print axioms finalCheck
end
end Current.Wide.Arch.CrestPass
