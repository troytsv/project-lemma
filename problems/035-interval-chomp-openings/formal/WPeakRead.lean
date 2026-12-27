import WPeakWord
namespace Current.Wide.Peak
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m : Nat} {P Q : Pos} {l : List Ink}

theorem un1 (v : Bool) (s : Nat) : tick 1 v s=Bell.pulse 1 v s := by rfl
theorem un2 (v : Bool) (s : Nat) : tick 2 v s=Bell.pulse 2 v s := by rfl
theorem un3 (v : Bool) (s : Nat) : tick 3 v s=Bell.pulse 3 v s := by rfl

theorem startRead (s : 3≤a) :
    listen key P (fixed a p) 0=Bell.state a 0 P := by
  simp only [fixed,listen,tagT_code,tagR_code,tagU_code,tagA_code,tagB_code,
    tagC_code,tagE_code,idle,un1,un2]
  rw [show a-1=a-3+2 by omega,show a-2=a-3+1 by omega]
  exact Bell.init s P

theorem tileRead :
    listen key P (tile a p i) (Bell.state a i P)=Bell.state a (i+1) P := by
  simp only [tile,listen,tagX_code,tagW_code,tagF_code,tagT_code,tagE_code,
    tagR_code,tagU_code,idle,un2,un3,Bell.next]

theorem bandRead :
    listen key P (band a p i r) (Bell.state a i P)=Bell.state a (i+r) P := by
  induction r generalizing i with
  | zero => rfl
  | succ r ih =>
    rw [band,listenApp,tileRead,ih,show i+1+r=i+(r+1) by omega]

theorem capRead (h : 4≤p) (m : ∀ x, P x → target a p x) :
    listen key P (endcap a p) (Bell.state a (p-1) P)=Bell.state a p P := by
  have k : Fan.present P (a+p-1)=false := by
    have f : ¬ P (a+p-1) := fun e=>(m _ e).2 (.inl rfl)
    simp [Fan.present,f]
  have r := Bell.next (a:=a) (i:=p-1) (P:=P)
  rw [show a+(p-1)=a+p-1 by omega,k,show p-1+1=p by omega] at r
  simp only [endcap,listen,tagX_code,tagF_code,tagZ_code,idle,un2,k]
  exact r

theorem pairRead : listen key P (pairs a p i n) k=k := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [pairs,listenApp];simp only [ru,listen,tagR_code,tagU_code,idle,ih]

theorem stripRead : listen key P (strip a p i n) k=k := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [strip,listen];simp only [tagU_code,idle,ih]

theorem checkRead (s : Size a p n g) (P : Pos) (m : ∀ x, P x → target a p x) :
    bell.yes (listen key P (word a p n g) 0)=true ↔ EvenCut.earlier a (p+4) P := by
  have := s.wide
  rw [word,listenApp,startRead (by omega),listenApp,bandRead,Nat.zero_add,listenApp,
    capRead s.start m,listenApp,pairRead,stripRead]
  exact Bell.lit _ _ _
#print axioms checkRead
end
end Current.Wide.Peak

