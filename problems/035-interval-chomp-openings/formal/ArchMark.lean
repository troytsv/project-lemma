import WPass
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}

/-- An N to the right is available for a generator cut when their count is odd.
The four flags remember which parities of D and positive Q have occurred
since such a cut. The upper and lower extremes only matter at the end. -/
structure State where
  e : Bool
  d : Bool
  q : Bool
  w : Bool
  odd : Bool
  low : Bool
  any : Bool
  high : Bool
deriving DecidableEq

def blank : State := ⟨false,false,false,false,false,false,false,false⟩

def State.store (s : State) :=
  s.e.toNat+2*(s.d.toNat+2*(s.q.toNat+2*(s.w.toNat+
    2*(s.odd.toNat+2*(s.low.toNat+2*(s.any.toNat+2*s.high.toNat))))))

def fetch (v : Nat) : State :=
  ⟨v.testBit 0,v.testBit 1,v.testBit 2,v.testBit 3,v.testBit 4,
    v.testBit 5,v.testBit 6,v.testBit 7⟩

theorem restore (s : State) : fetch s.store=s := by
  have h : ∀ v d q w o l n a, fetch (State.store ⟨v,d,q,w,o,l,n,a⟩)=⟨v,d,q,w,o,l,n,a⟩ := by decide +kernel
  cases s;apply h

def State.readQ (s : State) (b : Bool) :=
  if b then { s with e:=s.q, d:=s.w, q:=s.e, w:=s.d } else s

def State.readD (s : State) (b j : Bool) :=
  if b then { s with e:=s.d, d:=s.e, q:=s.w, w:=s.q, low:=j } else s

def State.readN (s : State) (b j : Bool) :=
  { s with e:=s.e || s.odd, odd:=s.odd != b, any:=s.any || b, high:=if b && !s.any then j else s.high }

def State.act (s : State) (op : Nat) (b : Bool) : State :=
  match op with
  | 1 => s.readQ b
  | 2 => s.readD b true
  | 3 => s.readD b false
  | 4 => s.readN b true
  | 5 => s.readN b false
  | 6 => {s with low:=s.low != b}
  | _ => s

def State.alarm (s : State) := s.d && (s.low == s.high)

def mark : Monitor :=
  ⟨fun op b v=>((fetch v).act op b).store,fun v=>(fetch v).alarm⟩
#print axioms restore
end
end Current.Wide.Arch

