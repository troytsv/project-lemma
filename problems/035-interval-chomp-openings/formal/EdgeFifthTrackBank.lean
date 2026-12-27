import EdgeFifthTrack
namespace Screen.DuoPass.EdgeFifth.Solo
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Current.Wide.Arch.CoastPass
noncomputable section
variable {a c k m i j u v l b x y : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def prevent : Track := ⟨false,false,[(first,first,7),(first,first,15),(first,first,16),
  (pair,first,7),(first,pair,7)],
  [(171,0),(172,0),(174,0),(175,0),(205,0),(206,0),(211,0),(212,0),
   (214,0),(217,0),(631,0),(653,0),(660,0),(727,0),(729,0),(790,0)],
  [(solid,behindH),(solid,pair),(first,behindH)],true,0⟩
def removeA : Track := ⟨true,false,[(notch,first,7),(first,first,15),(first,first,16)],
  [(130,2),(131,0),(142,2),(143,0),(145,0),(146,2),(172,2),(174,2),(175,0),(204,2),
   (205,0),(206,2),(211,2),(212,0),(214,0),(488,2),(497,2),(516,0),(519,0),(631,0),
   (653,2),(660,2),(727,2),(729,0),(790,0)],[(solid,behindH)],false,1⟩
def preventTwo : Track := ⟨true,false,[(first,first,7)],
  [(171,2),(172,0),(174,0),(175,2),(205,2),(206,0),(212,2),(631,2),(653,0),(727,0),(729,2)],
  [(behindH,behindH)],true,0⟩
def linkedEven : Track := ⟨true,true,[(first,first,7)],
  [(171,0),(172,2),(174,3),(175,1),(206,3),(212,0),(631,0),(653,3)],
  [(behindH,behindH)],true,1⟩
def linkedOdd : Track := ⟨true,true,[(first,first,15),(first,first,16)],
  [(172,2),(175,1),(206,3),(211,2),(212,0),(214,1),(660,2),(790,1)],
  [(behindH,behindH)],true,1⟩

theorem preventOk : prevent.accept 0=true := by decide +kernel
theorem removeOk : removeA.accept 1=true := by decide +kernel
theorem twoOk : preventTwo.accept 1=true := by decide +kernel
theorem evenOk : linkedEven.accept 0=true := by decide +kernel
theorem oddOk : linkedOdd.accept 1=true := by decide +kernel
#print axioms preventOk
#print axioms removeOk
#print axioms twoOk
#print axioms evenOk
#print axioms oddOk
end
end Screen.DuoPass.EdgeFifth.Solo
