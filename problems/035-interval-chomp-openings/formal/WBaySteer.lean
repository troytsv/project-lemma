import WBayCopy
namespace Current.Wide.Bay
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m e : Nat} {P Q : Pos} {l : List Ink}

open Lens

theorem copy (s : Size a p n g) (h : Whole a p n g P) (x w e r f i : Nat) (b : i<p) :
    Probe a p P i (i+1) (chunk a p P i x w e r f) (Fan.col a p i x w e r f) := by
  refine ⟨?_,rfl,?_,?_⟩
  · intro z v u;simp [chunk] at v;rcases v with rfl|rfl|rfl <;>rfl
  · have k := Bell.next a i P
    rw [Fan.present_iff.mpr (h.all i b)] at k
    exact k
  intro j v z
  have m:=mainSites s h v b
  have u:=frontR (a:=a) (p:=p) (x:=p+4+i) P (by omega) (by omega) j
  simp only [chunk,roll,Action.shift,Action.fresh,Bool.toNat_true,Bool.toNat_false,
       Nat.add_zero,Fan.col,run,feed,Fan.tagX,Fan.tagW,Fan.tagE,Fan.tagR,Fan.tagF,↓reduceIte]
  unfold Fan.present at u m ⊢
  rw [show 2*a-(p+3)=2*a-p-3 by omega,m.1,m.2.1,m.2.2.1,m.2.2.2,u]
  rcases Nat.lt_trichotomy j i with k|rfl|k
  · simp [mode,k,show j<i+1 by omega,Nat.ne_of_gt k,Nat.le_of_lt k,
      Nat.not_lt.mpr (Nat.le_of_lt k)]
  · simp [mode,Action.fresh]
  simp [mode,Action.fresh,k,Nat.ne_of_lt k,Nat.not_lt.mpr (Nat.le_of_lt k),
    show ¬j<i+1 by omega,show ¬j≤i by omega]

theorem fork (a p i t : Nat) (P : Pos) (b : Bool) :
    Probe a p P i i [⟨.fork t,b⟩] [⟨t,branch,b.toNat⟩] := by
  refine ⟨?_,rfl,rfl,?_⟩
  · intro v m;obtain rfl:=List.mem_singleton.mp m;intro;rfl
  intro j _ z
  cases b <;> rfl

end
end Current.Wide.Bay

