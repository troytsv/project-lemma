import EdgeFifthScanner
namespace Screen.DuoPass.EdgeFifth.Solo
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Current.Wide.Arch.CoastPass
noncomputable section
variable {a c k m i j u v l b x y : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def edgeD : Graph
  | 1=>[(pair,1),(behindH,1),(dropD,0)]
  | _=>[(pair,0),(first,0)]
def highD : Graph
  | 1=>[(pair,1),(dropD,0)]
  | _=>[(pair,0),(first,0)]
def endD : Nat → List (Joint × Joint)
  | 1=>[(behindH,dropD),(dropD,pair)]
  | _=>[(first,pair)]
def scanD : Scanner :=
  ⟨[(115,0),(0,0),(440,0),(626,1),(1160,0),(86,0),(100,0),(98,0),(1171,1),
    (407,0),(119,0),(682,0),(624,0),(746,0),(634,1),(157,1),(635,1),(371,0),
    (156,1),(1163,1),(183,0),(409,0),(110,0),(633,0),(625,1),(1162,1),(410,0)],
    ⟨true,true,true⟩,byTwo edgeD,byEnd edgeD endD,0⟩

def edgeN : Graph
  | 1=>[(first,1),(pair,1),(notch,0),(lastN,0)]
  | _=>[(solid,0),(behindH,0)]
def highN : Graph := fun _=>[(first,1)]
def endN : Nat → List (Joint × Joint)
  | 1=>[(first,lastN),(notch,behindH)]
  | _=>[(solid,behindH)]
def scanN : Scanner :=
  ⟨[(0,0),(653,1),(174,1),(729,1),(727,1),(631,1),(630,0),(205,1),
    (171,1),(173,0),(170,0),(652,0)],right,byTwo edgeN,byEnd edgeN endN,0⟩
theorem startD : enter scanD edgeD highD 6=true := by decide +kernel
theorem loopD : running scanD=true := by decide +kernel
theorem stopD : stopping scanD=true := by decide +kernel
theorem startN : enter scanN edgeN highN 7=true := by decide +kernel
theorem loopN : running scanN=true := by decide +kernel
theorem stopN : stopping scanN=true := by decide +kernel

#print axioms loopN
#print axioms loopD
end
end Screen.DuoPass.EdgeFifth.Solo
