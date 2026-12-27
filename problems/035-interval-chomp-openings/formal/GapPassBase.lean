import GapPassGuard
import CrestPassSettle
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open CrestPass

inductive Exit where
  | oneB | farX | lowX | farQ | lowQ | lowB

namespace Exit

def last : Exit → Bool
  | .lowX | .lowQ => false
  | _ => true

def head : Exit → Bool
  | .oneB | .farQ | .lowQ => false
  | _ => true

def holes : Exit → Nat
  | .farX | .farQ => 1
  | _ => 0

def parity : Exit → Nat
  | .farQ | .lowQ | .lowB => 1
  | _ => 0

def full : Exit → Bool
  | .farQ | .lowQ => true
  | _ => false

def states : Exit → List (Nat × Nat × Nat)
  | .oneB => [(193,0,0),(194,1,0),(195,1,0),(196,0,0),(197,1,0),(198,0,0),(199,0,0),(200,1,0),(215,1,0),(216,0,0),(773,1,0),(774,0,0)]
  | .farX => [(176,1,0),(177,0,0),(178,0,0),(179,1,0),(193,0,1),(193,1,0),(194,0,0),(194,1,1),(195,0,0),(195,1,1),(196,0,1),(196,1,0),(197,0,0),(197,1,1),(198,0,1),(198,1,0),(199,0,1),(199,1,0),(200,0,0),(200,1,1),(215,0,0),(215,1,1),(216,0,1),(216,1,0),(689,0,0),(690,1,0),(691,1,0),(692,0,0),(730,1,0),(731,0,0),(773,0,0),(773,1,1),(774,0,1),(774,1,0)]
  | .lowX => [(193,0,0),(194,1,0),(195,1,0),(196,0,0),(197,1,0),(198,0,0),(199,0,0),(200,1,0),(215,1,0),(216,0,0),(773,1,0),(774,0,0)]
  | .farQ => [(177,1,0),(195,1,0),(200,1,0),(215,1,0),(216,1,1)]
  | .lowQ => [(216,1,0)]
  | .lowB => [(193,1,0),(194,0,0),(195,0,0),(196,1,0),(197,0,0),(198,1,0),(199,1,0),(200,0,0),(215,0,0),(216,1,0),(773,0,0),(774,1,0)]

def fits (d : Exit) (u : Joint) := d.full=true → u.q=true
instance (d : Exit) (u : Joint) : Decidable (fits d u) := by unfold fits; infer_instance

theorem startOK (d : Exit) : (rim.all fun p => glyphs.all fun u =>
    glyphs.all fun v => glyphs.all fun w =>
    let cost := p.2+space u.h+space v.h+space w.h
    if cost≤d.holes ∧ u.q=false ∧ d.fits v ∧ d.fits w then
      decide ((openAt u v w p.1,(d.parity+v.q.toNat+w.q.toNat)%2,d.holes-cost) ∈ d.states)
    else true)=true := by cases d <;> decide +kernel

theorem stepOK (d : Exit) : (d.states.all fun p => glyphs.all fun u =>
    glyphs.all fun v =>
    let cost := space u.h+space v.h
    if cost≤p.2.2 ∧ d.fits u ∧ d.fits v then
      decide ((stride u v p.1,(p.2.1+u.q.toNat+v.q.toNat)%2,p.2.2-cost) ∈ d.states)
    else true)=true := by cases d <;> decide +kernel

theorem endOK (d : Exit) : (d.states.all fun p => glyphs.all fun u =>
    glyphs.all fun v => glyphs.all fun w =>
    if p.2.1=u.q.toNat ∧ p.2.2=space u.h+space v.h+space w.h ∧
      d.fits u ∧ v.q=false ∧ w.q=d.head then
      doneAt u v w ⟨true,true,d.last⟩ p.1 == 1
    else true)=true := by cases d <;> decide +kernel

#print axioms startOK
#print axioms stepOK
#print axioms endOK
end Exit
end
end Screen.Coast.GapPass
