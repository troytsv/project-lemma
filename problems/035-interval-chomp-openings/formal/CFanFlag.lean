import CFanWord
namespace Current.Fan
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}

structure FState where
  seenE : Bool
  gapR : Bool
  seenF : Bool
  gapX : Bool
  gapW : Bool
  parity : Bool
  high : Bool
  low : Bool
  hit : Bool

structure Round where
  X : Bool
  W : Bool
  E : Bool
  R : Bool
  F : Bool

structure Frame where
  X : Nat
  W : Nat
  E : Nat
  R : Nat
  F : Nat

def Frame.tick (r : Frame) (b : Round) (v : Nat) :=
  hop r.F b.F (hop r.R b.R (hop r.E b.E (hop r.W b.W (hop r.X b.X v))))

def fstSeq (w e r u d s v m t : Bool) (h : Nat) : Nat :=
  hop A8 t (hop A7 m (hop A6 v (hop A5 s (hop A4 d (hop A3 u
    (hop A2 r (hop A1 e (hop A0 w h))))))))

def newState (w e r u d s v m t : Bool) : FState :=
  ⟨e || d || m, !(r && s && t), false, false, !(w && u && v), w != u, v, false,
    (e && (!w || !r)) || (d && (!w || !u)) || ((e || d) && !s) ||
    (m && !(w && u && v)) || ((e || d || m) && !t)⟩

def FState.next (s : FState) (b : Round) (odd : Bool) : FState :=
  let x := s.gapX || !b.X
  let w := s.gapW || !b.W
  let r := s.gapR || !b.R
  let e := s.seenE || b.E
  let h := s.high != b.X
  let l := s.low != b.W
  ⟨e,r,s.seenF || b.F,x,w,s.parity,h,l,
    s.hit || (b.W && x) || (b.E && w) || (e && !b.R) ||
    (b.F && (r || !x)) || (s.seenF && (!b.X || !b.R)) ||
    ((s.parity == odd) && !h && !l)⟩

def FState.key (s : FState) :=
  s.seenE.toNat + 2*s.gapR.toNat + 4*s.seenF.toNat + 8*s.gapX.toNat +
  16*s.gapW.toNat + 32*s.parity.toNat + 64*s.high.toNat + 128*s.low.toNat

def FState.id (s : FState) (table : Nat) :=
  if s.hit then 1 else read16 table s.key

def Tagged (lut : Nat) (s : FState) (v : Nat) := s.id lut = v ∧ v≠65535
def bothB (f : Bool → Bool) := f false && f true
theorem bothUse {f : Bool → Bool} (h : bothB f=true) (u : Bool) : f u=true := by
  cases u <;> simp_all [bothB]

def allStates (p : FState → Bool) :=
  bothB fun a=>bothB fun b=>bothB fun c=>bothB fun d=>bothB fun e=>
  bothB fun f=>bothB fun g=>bothB fun h=>bothB fun i=>p ⟨a,b,c,d,e,f,g,h,i⟩
def allRounds (p : Round → Bool) :=
  bothB fun x=>bothB fun w=>bothB fun e=>bothB fun r=>bothB fun f=>p ⟨x,w,e,r,f⟩

theorem stateUse {f : FState → Bool} (h : allStates f=true) (s : FState) : f s=true := by
  cases s with | mk a b c d e g j k l =>
    exact bothUse (bothUse (bothUse (bothUse (bothUse (bothUse (bothUse (bothUse (bothUse h a)
      b) c) d) e) g) j) k) l

theorem roundUse {f : Round → Bool} (h : allRounds f=true) (r : Round) : f r=true := by
  cases r with | mk a b c d e => exact bothUse (bothUse (bothUse (bothUse (bothUse h a) b) c) d) e

def StepLink (f g : Nat) (prep : Nat → Nat) (r : Frame) (odd : Bool) : Prop :=
  ∀ s b v, Tagged f s v → Tagged g (FState.next s b odd) (r.tick b (prep v))

def checkStep (f g : Nat) (prep : Nat → Nat) (r : Frame) (odd : Bool) :=
  allStates fun s =>
  let u := s.id f
  u==65535 || allRounds fun b=>
    let v := (s.next b odd).id g
    v != 65535 && v == r.tick b (prep u)

theorem stepLink {f g prep r odd} (h : checkStep f g prep r odd=true) :
    StepLink f g prep r odd := by
  rintro s b _ ⟨rfl,hn⟩
  have k := stateUse h s
  simp only [Bool.or_eq_true,beq_iff_eq] at k
  have t := roundUse (k.resolve_left hn) b
  simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq] at t
  exact ⟨t.2,t.2 ▸ t.1⟩

end
end Current.Fan
