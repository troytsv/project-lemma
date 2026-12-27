import WLink
import CBulk
set_option maxRecDepth 500000
set_option maxHeartbeats 0
namespace Current.Wide.Bay
def tagA : Role := ⟨true,0,1,0,0⟩
def tagU : Role := ⟨true,0,5,0,30⟩
def tagT : Role := ⟨true,0,0,6,62⟩
def tagB : Role := ⟨true,0,2,0,0⟩
def tagC : Role := ⟨true,0,3,0,0⟩
def tagR : Role := ⟨true,0,4,0,0⟩
def tagY : Role := ⟨true,0,0,4,62⟩
def tagH : Role := ⟨true,1,6,0,0⟩
def tagD : Role := ⟨true,0,0,0,92⟩
def tagI : Role := ⟨true,2,6,0,128⟩
def tagG : Role := ⟨true,0,0,0,88⟩
def tagJ : Role := ⟨true,2,6,0,256⟩
def tagK : Role := ⟨true,0,0,0,80⟩
def tagW : Role := ⟨true,2,6,0,0⟩
def tagE : Role := ⟨true,0,0,0,64⟩
def tagF : Role := ⟨true,0,0,0,30⟩
def key (d : Role) : Nat :=
  if d=tagA then 1 else
  if d=tagU then 5 else
  if d=tagT then 6 else
  if d=tagB then 2 else
  if d=tagC then 3 else
  if d=tagR then 4 else
  if d=tagY then 7 else
  if d=tagH then 8 else
  if d=tagD then 9 else
  if d=tagI then 10 else
  if d=tagG then 11 else
  if d=tagJ then 12 else
  if d=tagK then 13 else
  if d=tagW then 14 else
  if d=tagE then 15 else
  if d=tagF then 16 else
  0
theorem keySkip : key branch=0 := by decide +kernel
theorem tagA_code : key tagA=1 := by decide +kernel
theorem tagU_code : key tagU=5 := by decide +kernel
theorem tagT_code : key tagT=6 := by decide +kernel
theorem tagB_code : key tagB=2 := by decide +kernel
theorem tagC_code : key tagC=3 := by decide +kernel
theorem tagR_code : key tagR=4 := by decide +kernel
theorem tagY_code : key tagY=7 := by decide +kernel
theorem tagH_code : key tagH=8 := by decide +kernel
theorem tagD_code : key tagD=9 := by decide +kernel
theorem tagI_code : key tagI=10 := by decide +kernel
theorem tagG_code : key tagG=11 := by decide +kernel
theorem tagJ_code : key tagJ=12 := by decide +kernel
theorem tagK_code : key tagK=13 := by decide +kernel
theorem tagW_code : key tagW=14 := by decide +kernel
theorem tagE_code : key tagE=15 := by decide +kernel
theorem tagF_code : key tagF=16 := by decide +kernel
end Current.Wide.Bay
