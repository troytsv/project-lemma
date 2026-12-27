import DuoPassYPairsDefs
namespace Screen.DuoPass.Y
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000


namespace Cycle
structure Stamp where
  active : Nat
  tip : Bool
  prev : Bool
  debt : Nat
  deriving DecidableEq, Repr

def bits := [true,false]
def cost (x y : Bool) : Nat := if x=y then 0 else 1
def valid (z : Stamp) (u v : Joint) :=
 ((z.prev && u.q) || (u.h && v.h))
def charge (z : Stamp) (u v : Joint) := cost z.prev u.q + cost u.h v.h
def stepZ (z : Stamp) (u v : Joint) : Stamp :=
  ⟨stride u v z.active,z.tip,v.q,z.debt - charge z u v⟩
def allowedZ (z : Stamp) (u v : Joint) := valid z u v && decide (charge z u v≤z.debt)

def start (p : Nat × Nat) (b : Bool) (t u v : Joint) : Stamp :=
  ⟨openAt t u v p.1,b,v.q,p.2-(cost b t.h + cost t.q u.q + cost u.h v.h)⟩
def okStart (p : Nat × Nat) (b : Bool) (t u v : Joint) :=
  ((t.q && u.q) || (u.h && v.h)) &&
  decide (cost b t.h + cost t.q u.q + cost u.h v.h ≤ p.2)
def starts := [((7,0):Nat × Nat),(15,1),(16,1)]

def cross (z : Stamp) (u v : Joint) :=
  z.debt==3 && z.prev && u.q && !u.h && v.h
def crossed (z : Stamp) (u v : Joint) :=
  z.debt==2 && z.prev && !u.q && u.h && v.h
def crossing (z : Stamp) (u v : Joint) : Stamp :=
  {stepZ z u v with debt := if cross z u v then 2 else 0}
def crossIn (p : Nat × Nat) (b : Bool) (t u v : Joint) :=
  p.2==0 && t.q && t.h && !u.q && u.h && v.h && !b
def crossOut (p : Nat × Nat) (b : Bool) (t u v : Joint) :=
  p.2==0 && t.q && (t.h==b) && u.q && !u.h && v.h
def beginZ (p : Nat × Nat) (b : Bool) (t u v : Joint) : Stamp :=
  {start p b t u v with debt := if crossOut p b t u v then 2 else 0}

def bank : List Stamp :=
   [⟨200,true,true,3⟩,
    ⟨198,true,false,3⟩,
    ⟨195,true,true,3⟩,
    ⟨193,true,false,3⟩,
    ⟨179,false,true,3⟩,
    ⟨177,false,false,3⟩,
    ⟨174,false,true,3⟩,
    ⟨171,false,false,3⟩,
    ⟨200,true,true,0⟩,
    ⟨198,true,false,0⟩,
    ⟨196,true,true,2⟩,
    ⟨195,true,true,0⟩,
    ⟨194,true,false,2⟩,
    ⟨193,true,false,0⟩,
    ⟨216,false,true,0⟩,
    ⟨197,false,false,0⟩,
    ⟨179,false,true,0⟩,
    ⟨177,false,false,0⟩,
    ⟨175,false,true,2⟩,
    ⟨174,false,true,0⟩,
    ⟨172,false,false,2⟩,
    ⟨171,false,false,0⟩,
    ⟨216,true,true,1⟩,
    ⟨215,true,true,0⟩,
    ⟨197,true,false,1⟩,
    ⟨196,true,true,1⟩,
    ⟨194,true,false,1⟩,
    ⟨177,true,true,0⟩,
    ⟨179,true,false,0⟩,
    ⟨214,true,true,0⟩,
    ⟨211,true,false,0⟩,
    ⟨196,false,true,0⟩,
    ⟨194,false,false,0⟩,
    ⟨177,false,true,1⟩,
    ⟨176,false,true,0⟩,
    ⟨179,false,false,1⟩,
    ⟨178,false,false,0⟩,
    ⟨206,false,true,0⟩,
    ⟨214,false,true,1⟩,
    ⟨212,false,false,0⟩,
    ⟨211,false,false,1⟩,
    ⟨215,true,true,3⟩,
    ⟨178,false,false,3⟩,
    ⟨692,false,true,2⟩,
    ⟨691,false,true,3⟩,
    ⟨690,false,false,2⟩,
    ⟨689,false,false,3⟩,
    ⟨730,false,true,3⟩,
    ⟨692,false,false,3⟩,
    ⟨206,false,true,3⟩,
    ⟨212,false,false,3⟩,
    ⟨631,false,false,3⟩,
    ⟨196,true,false,0⟩,
    ⟨199,false,true,0⟩,
    ⟨691,false,true,0⟩,
    ⟨689,false,false,0⟩,
    ⟨730,false,true,0⟩,
    ⟨692,false,false,0⟩,
    ⟨175,false,false,0⟩,
    ⟨631,false,false,0⟩,
    ⟨197,true,true,0⟩,
    ⟨774,true,false,0⟩,
    ⟨199,true,true,1⟩,
    ⟨176,true,false,0⟩,
    ⟨692,true,true,0⟩,
    ⟨690,true,false,0⟩,
    ⟨731,true,true,0⟩,
    ⟨691,true,false,0⟩,
    ⟨175,true,true,0⟩,
    ⟨172,true,false,0⟩,
    ⟨660,true,false,0⟩,
    ⟨176,false,false,1⟩,
    ⟨692,false,true,1⟩,
    ⟨690,false,false,1⟩,
    ⟨731,false,true,1⟩,
    ⟨691,false,false,1⟩,
    ⟨175,false,true,1⟩,
    ⟨172,false,false,1⟩,
    ⟨660,false,false,1⟩,
    ⟨199,true,true,2⟩,
    ⟨197,true,false,2⟩,
    ⟨176,false,true,3⟩,
    ⟨731,false,true,2⟩,
    ⟨691,false,false,2⟩,
    ⟨199,true,false,0⟩,
    ⟨178,true,true,0⟩,
    ⟨178,false,true,1⟩,
    ⟨731,false,false,0⟩,
    ⟨178,false,true,2⟩,
    ⟨176,false,false,2⟩]

def arm (p : Nat × Nat) (b : Bool) (t u v : Joint) :=
  {start p b t u v with debt:=3}

theorem enter : starts.all (fun p=>bits.all fun b=>glyphs.all fun t=>
    glyphs.all fun u=>glyphs.all fun v=>
      (if okStart p b t u v then decide (start p b t u v ∈ bank) else true) &&
      (if okStart p b t u v && p.2==0 then decide (arm p b t u v ∈ bank) else true) &&
      (if crossIn p b t u v || crossOut p b t u v then decide (beginZ p b t u v ∈ bank) else true))
    = true := by decide +kernel

def direct (z : Stamp) (u v : Joint) :=
  (z.debt<2 && allowedZ z u v) || (z.debt==3 && valid z u v && charge z u v==0)

theorem pass : bank.all (fun z=>glyphs.all fun u=>glyphs.all fun v=>
    (if direct z u v then decide (stepZ z u v ∈ bank) else true) &&
    (if cross z u v || crossed z u v then decide (crossing z u v ∈ bank) else true)) = true := by
  decide +kernel

theorem finish : bank.all (fun z=>bits.all fun q=>
    if cost z.prev q==z.debt || (z.debt==2 && z.prev && !q) then
      decide (doneAt ⟨q,true,true,true⟩ behindH behindH ⟨true,true,z.tip⟩ z.active = 1)
    else true) = true := by decide +kernel

#print axioms enter
#print axioms pass
#print axioms finish
end Cycle

end
end Screen.DuoPass.Y

