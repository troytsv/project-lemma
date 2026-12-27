import ArchState
import WCrestCore
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
open Pins Crest

def tail (a j : Nat) : List Ink :=
  [⟨tagS,3*a+j,false⟩,⟨tagR,2*a+j,false⟩]

def row (a k j : Nat) : List Ink :=
  [⟨tagQ,3*a+j,false⟩,⟨if odd j then tagD else tagV,2*a+j,false⟩,
    ⟨tagH,3*a+k+j,false⟩,⟨if odd j then tagN else tagU,2*a+k+j,false⟩]

def base (a : Nat) : List Ink :=
  [⟨tagX,2*a,false⟩,⟨tagO,3*a,false⟩,⟨tagZ,4*a,false⟩]

def below (a k : Nat) : Nat → List Ink
  | 0 => base a
  | j+1 => row a k (j+1) ++ below a k j

def extra (a n : Nat) : Nat → List Ink
  | 0 => []
  | j+1 => tail a (n+(j+1)) ++ extra a n j

def line (a k n : Nat) := extra a n (k-n) ++ below a k n

def hear (P : Pos) : List Ink → State → State
  | [],s => s
  | u::w,s => hear P w (s.act (Crest.key u.d) (ink P u.x))

variable {v w : List Ink} {s : State} {l : List Tile}

theorem hearApp : hear P (v++w) s=hear P w (hear P v s) := by
  induction v generalizing s with
  | nil => rfl
  | cons j v ih => rw [List.cons_append,hear,ih,hear]

theorem heard (h : Printed l w) :
    scan mark (code Crest.key) (feed P) l s.store=(hear P w s).store := by
  induction h generalizing s with
  | nil => rfl
  | skip d ih =>
    rw [scan]
    simp only [mark,code,keySkip,restore,State.act] at *
    exact ih
  | bit d v ih =>
    rw [scan,hear]
    change scan mark _ _ _ ((fetch s.store).act (Crest.key _) _).store=_
    rw [restore]
    simp only [feed,d,↓reduceIte,ink] at *
    exact ih

theorem hearExtra : hear P (extra a n j) s=s := by
  induction j with
  | zero => rfl
  | succ j ih =>
    rw [extra,hearApp,tail,hear,tagS_code,hear,tagR_code,hear]
    exact ih

theorem hearRow : hear P (row a k j) s=join a k j P s := by
  by_cases e : odd j=true
  · simp only [row,e,↓reduceIte,hear,tagQ_code,tagD_code,tagH_code,tagN_code,join];rfl
  simp only [row,Bool.eq_false_iff.mpr e,hear,tagQ_code,tagH_code,join];rfl

theorem ends : hear P (base a) s=Arch.final s a P := rfl

theorem correct (g : Size a c k n) (r : Ready a c P) (u : j≤n) (h : Exact a k n (j+1) P s) :
    (hear P (below a k j) s).alarm=true ↔ Early a c P := by
  induction j generalizing s with
  | zero => rw [below,ends];exact finish g r h
  | succ j ih =>
    rw [below,hearApp,hearRow];exact ih (by omega) (lower g h (by omega) u)

theorem carries (g : Size a c k n) (r : Ready a c P) (h : Printed l (line a k n)) :
    mark.yes (scan mark (code Crest.key) (feed P) l 0)=true ↔ Early a c P := by
  rw [show 0=blank.store from rfl,heard h,line,hearApp,hearExtra]
  change (fetch _).alarm=true ↔ _
  rw [restore];exact correct g r (Nat.le_refl _) (start g)
#print axioms carries
end
end Current.Wide.Arch

