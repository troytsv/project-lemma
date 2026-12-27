import WLink
import CBulk
set_option maxRecDepth 500000
set_option maxHeartbeats 0
namespace Current.Wide.Crest
def tagS : Role := ⟨true,0,0,2,16384⟩
def tagR : Role := ⟨true,1,4,0,32768⟩
def tagQ : Role := ⟨true,0,0,2,8192⟩
def tagV : Role := ⟨true,1,3,0,4096⟩
def tagH : Role := ⟨true,0,0,4,65560⟩
def tagU : Role := ⟨true,2,2,0,1024⟩
def tagD : Role := ⟨true,1,3,0,2048⟩
def tagN : Role := ⟨true,2,2,0,512⟩
def tagX : Role := ⟨true,1,1,0,128⟩
def tagO : Role := ⟨true,0,2,0,258⟩
def tagZ : Role := ⟨true,0,0,0,131094⟩
def key (d : Role) : Nat :=
  if d=tagQ then 1 else
  if d=tagV then 3 else
  if d=tagU then 5 else
  if d=tagD then 2 else
  if d=tagN then 4 else
  if d=tagX then 3 else
  if d=tagO then 6 else
  0
theorem keySkip : key branch=0 := by decide +kernel
theorem tagS_code : key tagS=0 := by decide +kernel
theorem tagR_code : key tagR=0 := by decide +kernel
theorem tagQ_code : key tagQ=1 := by decide +kernel
theorem tagV_code : key tagV=3 := by decide +kernel
theorem tagH_code : key tagH=0 := by decide +kernel
theorem tagU_code : key tagU=5 := by decide +kernel
theorem tagD_code : key tagD=2 := by decide +kernel
theorem tagN_code : key tagN=4 := by decide +kernel
theorem tagX_code : key tagX=3 := by decide +kernel
theorem tagO_code : key tagO=6 := by decide +kernel
theorem tagZ_code : key tagZ=0 := by decide +kernel
end Current.Wide.Crest
