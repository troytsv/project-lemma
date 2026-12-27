import CCoveWord
namespace Current.Cove
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m : Nat} {P Q : Pos} {l : List Ink}

open Bell
theorem keyY : key tagY=0 := by decide +kernel
theorem keyH : key tagH=0 := by decide +kernel
theorem keyZ : key tagZ=0 := by decide +kernel
theorem keyK : key tagK=0 := by decide +kernel
theorem keyR : key tagR=0 := by decide +kernel
theorem keyU : key tagU=0 := by decide +kernel
theorem keyA : key tagA=1 := by decide +kernel
theorem keyD : key tagD=0 := by decide +kernel
theorem keyB : key tagB=1 := by decide +kernel
theorem keyG : key tagG=0 := by decide +kernel
theorem keyC : key tagC=2 := by decide +kernel
theorem keyT : key tagT=0 := by decide +kernel
theorem keyX : key tagX=2 := by decide +kernel
theorem keyW : key tagW=3 := by decide +kernel
theorem keyF : key tagF=0 := by decide +kernel
theorem keyI : key tagI=0 := by decide +kernel
theorem keyJ : key tagJ=0 := by decide +kernel
theorem keySkip : key branch=0 := by decide +kernel

theorem fixedRead : Pins.read key P (fixed a p) k=k := by
  simp only [fixed,Pins.read,keyY,keyH,keyZ,keyK,idle]

theorem pairRead : Pins.read key P (pairs a p i n) k=k := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih => rw [pairs,readApp];simp only [ru,Pins.read,keyR,keyU,idle,ih]

theorem stripRead : Pins.read key P (strip a p i n) k=k := by
  induction n generalizing i with
  | zero => rfl
  | succ n ih =>
    rw [strip,Pins.read]
    simp only [keyU,idle,ih]

theorem fenceRead (s : 3≤a) : Pins.read key P (fence a p t) 0=state a 0 P := by
  simp only [fence,Pins.read,keyA,keyD,keyB,keyG,keyC,keyT,idle]
  rw [show a-1=a-3+2 by omega,show a-2=a-3+1 by omega]
  exact Bell.init s P

theorem tileRead :
    Pins.read key P (tile a p t j i) (state a i P)=state a (i+1) P := by
  simp only [tile,Pins.read,keyX,keyW,keyF,keyT,idle,Bell.next]

theorem bandRead (q : i+r=p) :
    Pins.read key P (band a p t j i r) (state a i P)=state a p P := by
  induction r generalizing i with
  | zero => rw [show i=p by omega];rfl
  | succ r ih =>
    rw [band,readApp,tileRead]
    exact ih (i:=i+1) (by omega)

theorem checkRead (s : Size a p n g) (P : Pos) :
    alarm.yes (Pins.read key P (word a p n g t j) 0)=true ↔ EvenCut.earlier a (p+4) P := by
  have := s.wide
  rw [word,readApp,fixedRead,readApp,pairRead,readApp,stripRead,readApp,
    fenceRead (by omega),readApp,bandRead (by omega)]
  simp only [extra,Pins.read,keyI,keyJ,idle,lit]
#print axioms checkRead
end
end Current.Cove
