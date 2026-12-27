import WBayPaths
namespace Current.Wide.Bay
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m e : Nat} {P Q : Pos} {l : List Ink}

/-- The missing E lies in the last two pairs. Expose just its bits. -/
def bars (a p i : Nat) : List Bool → List Ink
  | []=>[]
  | b::l=>[⟨tagW,a+i,true⟩,⟨tagE,2*a+i,b⟩,⟨tagF,2*a-p-3+i,true⟩]++bars a p (i+1) l

def two (a p i : Nat) (P : Pos) : Lens.Script :=
  ⟨.fork (Fan.forkAt i),true⟩::game a p i P

def four (a p i : Nat) (P : Pos) : Lens.Script := rest a p i P 2

theorem longApp :
    longRun a p i (j+k) = longRun a p i j ++ longRun a p (i+j) k := by
  induction j generalizing i with
  | zero => simp [longRun]
  | succ j ih => rw [Nat.succ_add,longRun,longRun,List.append_assoc,ih,show i+1+j=i+(j+1) by omega]

theorem shortApp :
    shortRun a p i (j+k) = shortRun a p i j ++ shortRun a p (i+j) k := by
  induction j generalizing i with
  | zero => simp [shortRun]
  | succ j ih => rw [Nat.succ_add,shortRun,shortRun,List.append_assoc,ih,show i+1+j=i+(j+1) by omega]

theorem bandApp :
    band a p u i (j+k) = band a p u i j ++ band a p u (i+j) k := by
  induction j generalizing i with
  | zero => simp [band]
  | succ j ih => rw [Nat.succ_add,band,band,List.append_assoc,ih,show i+1+j=i+(j+1) by omega]

theorem readsApp :
    reads p P i (j+k) = reads p P i j ++ reads p P (i+j) k := by
  induction j generalizing i with
  | zero => simp [reads]
  | succ j ih => rw [Nat.succ_add,reads,reads,List.cons_append,ih,show i+1+j=i+(j+1) by omega]

end
end Current.Wide.Bay

