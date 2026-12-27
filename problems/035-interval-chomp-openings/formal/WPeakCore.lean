import WLink
import CBulk
set_option maxRecDepth 500000
set_option maxHeartbeats 0
namespace Current.Wide.Peak
def tagT : Role := ⟨true,0,0,14,30⟩
def tagR : Role := ⟨true,2,2,0,0⟩
def tagU : Role := ⟨true,3,0,2,6⟩
def tagA : Role := ⟨true,0,4,0,0⟩
def tagE : Role := ⟨true,0,3,4,18⟩
def tagB : Role := ⟨true,0,4,0,0⟩
def tagC : Role := ⟨true,0,4,0,256⟩
def tagX : Role := ⟨true,1,1,0,0⟩
def tagF : Role := ⟨true,3,3,6,4⟩
def tagW : Role := ⟨true,0,4,0,2⟩
def tagZ : Role := ⟨true,0,4,0,514⟩
def key (d : Role) : Nat :=
  if d=tagB then 1 else
  if d=tagC then 2 else
  if d=tagX then 2 else
  if d=tagW then 3 else
  if d=tagZ then 4 else
  0
theorem keySkip : key branch=0 := by decide +kernel
theorem tagT_code : key tagT=0 := by decide +kernel
theorem tagR_code : key tagR=0 := by decide +kernel
theorem tagU_code : key tagU=0 := by decide +kernel
theorem tagA_code : key tagA=1 := by decide +kernel
theorem tagE_code : key tagE=0 := by decide +kernel
theorem tagB_code : key tagB=1 := by decide +kernel
theorem tagC_code : key tagC=2 := by decide +kernel
theorem tagX_code : key tagX=2 := by decide +kernel
theorem tagF_code : key tagF=0 := by decide +kernel
theorem tagW_code : key tagW=3 := by decide +kernel
theorem tagZ_code : key tagZ=4 := by decide +kernel
end Current.Wide.Peak
