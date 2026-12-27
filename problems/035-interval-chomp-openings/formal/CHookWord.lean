import CHookData
import CWatchOK
import CAlarm
namespace Current.Hook
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}
open Watch Bell

def code (u : Tile) :=
  if u.d=tagX then 2 else if u.d=tagW then
    if u.t=A6 ∨ u.t=A7 then 1 else if u.t=A8 then 2 else 3
  else 0

def init (a p : Nat) : List Tile :=
  [⟨A0,tagQ,2*p+4⟩,⟨A1,tagS,2*p+5⟩,⟨A2,tagO,p⟩,⟨A3,tagD,p+1⟩,
   ⟨A4,tagH,a+p⟩,⟨A5,tagK,a+p+1⟩,⟨A6,tagW,a-3⟩,⟨A7,tagW,a-3+1⟩,
   ⟨A8,tagW,a-3+2⟩,⟨A9,tagE,2*a-1⟩,⟨A10,tagR,p+3⟩]

def col (a p i t₀ t₁ t₂ t₃ : Nat) : List Tile :=
  [⟨t₀,tagX,i⟩,⟨t₁,tagW,a+i⟩,⟨t₂,tagE,2*a+i⟩,⟨t₃,tagR,p+4+i⟩]

def first (a p : Nat) : List Tile :=
  init a p ++ col a p 0 A11 A12 A13 A14 ++ col a p 1 A15 A16 A17 A18 ++
    col a p 2 A19 A20 A21 A22

def block (a p i : Nat) :=
  if i=3 then col a p i A24 A25 A26 A27 ++ col a p (i+1) A28 A29 A30 A31
  else if i=5 then col a p i A33 A34 A35 A36 ++ col a p (i+1) A37 A38 A39 A40
  else col a p i A42 A43 A44 A45 ++ col a p (i+1) A46 A47 A48 A49

def forkAt (i : Nat) := if i=3 then A23 else if i=5 then A32 else A41

def tail (a p i : Nat) : List Tile :=
  [⟨A50,tagX,i⟩,⟨A51,tagW,a+i⟩,⟨A52,tagR,p+4+i⟩,⟨A53,tagI,2*a+p⟩,⟨A54,tagJ,2*a+p+1⟩]

def rest (a p i : Nat) : Nat → List Tile
  | 0 => ⟨forkAt i,branch,0⟩::tail a p i
  | n+1 => ⟨forkAt i,branch,1⟩::(block a p i++rest a p (i+2) n)
def word (a p n : Nat) := first a p ++ rest a p 3 n

def allOn : Feed := fun t=>t.d.site || decide (t.x=1)

structure Certified (L : Page) (B : Sheet) (z : Nat) (w : List Tile) : Prop where
  wired : Wired L w
  truth : Valid alarm code B w
  bright : run allOn w z=1

section
variable {L M N : Page} {B C F : Sheet} {i j t m : Nat} {l : List Tile} {d : Role}

theorem nextSite (e : Edge t d L M M) (v : Next alarm m t d B C C) 
    (site : d.site=true) (only : (code ⟨t,d,0⟩)=m)
    (eq : hop t true i=j) (z : Certified M C j l) :
    Certified L B i (⟨t,d,x⟩::l) := by
  have k : code ⟨t,d,x⟩ = m := only
  rw [←k] at v
  exact ⟨.more e (by intro b _; cases b <;> exact z.wired),
         .step v (by intro b _; cases b <;> exact z.truth),
         by rw [run,show allOn ⟨t,d,x⟩=true by simp [allOn,site],eq]; exact z.bright⟩

theorem halt (e : Edge t branch L M N) (v : Next alarm 0 t branch B C F)
    (eq : hop t false i=j) (z : Certified M C j l) :
    Certified L B i (⟨t,branch,0⟩::l) := by
  constructor
  · refine .more e ?_; intro b f
    have d : b=false := f rfl; subst b;exact z.wired
  · refine .step v ?_;intro b f
    have d : b=false := f rfl;subst b;exact z.truth
  rw [run,show allOn ⟨t,branch,0⟩=false by rfl,eq];exact z.bright

theorem loop (e : Edge t branch L M N) (v : Next alarm 0 t branch B C F)
    (eq : hop t true i=j) (z : Certified N F j l) :
    Certified L B i (⟨t,branch,1⟩::l) := by
  constructor
  · refine .more e ?_; intro b f
    have d : b=true := f rfl; subst b;exact z.wired
  · refine .step v ?_; intro b f
    have d : b=true := f rfl; subst b;exact z.truth
  rw [run,show allOn ⟨t,branch,1⟩=true by rfl,eq];exact z.bright
end

end
end Current.Hook
