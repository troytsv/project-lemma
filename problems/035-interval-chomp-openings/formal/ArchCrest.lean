import ArchGame
import WCrestWatch
import WCrestT0
import WCrestT1
import WCrestT104
import WCrestT118
import WCrestT125
import WCrestT130
import WCrestT134
import WCrestT138
import WCrestT142
import WCrestT144
import WCrestT146
import WCrestT148
import WCrestT149
import WCrestT15
import WCrestT29
import WCrestT41
import WCrestT52
import WCrestT65
import WCrestT79
import WCrestT92
set_option maxRecDepth 4000
namespace Current.Wide.Arch.CrestWord
noncomputable section
variable {a c k n i j m r : Nat}
open Pins Crest
def prefixA (a n : Nat) : Nat → List Tile
  | 0 => [⟨A0,branch,0⟩] ++ [
    ⟨A5,tagS,3*a+(n+1)⟩,
    ⟨A6,tagR,2*a+(n+1)⟩]
  | r+1 => ⟨A0,branch,1⟩::([
    ⟨A1,tagS,3*a+(n+(1+2*r+2))⟩,
    ⟨A2,tagR,2*a+(n+(1+2*r+2))⟩,
    ⟨A3,tagS,3*a+(n+(1+2*r+1))⟩,
    ⟨A4,tagR,2*a+(n+(1+2*r+1))⟩] ++ prefixA a n r)

def topA (a k m : Nat) : List Tile := [
    ⟨A7,tagQ,3*a+((3+2*m)+3)⟩,
    ⟨A8,tagV,2*a+((3+2*m)+3)⟩,
    ⟨A9,tagH,3*a+k+((3+2*m)+3)⟩,
    ⟨A10,tagU,2*a+k+((3+2*m)+3)⟩,
    ⟨A11,tagQ,3*a+((3+2*m)+2)⟩,
    ⟨A12,tagD,2*a+((3+2*m)+2)⟩,
    ⟨A13,tagH,3*a+k+((3+2*m)+2)⟩,
    ⟨A14,tagN,2*a+k+((3+2*m)+2)⟩,
    ⟨A15,tagQ,3*a+((3+2*m)+1)⟩,
    ⟨A16,tagV,2*a+((3+2*m)+1)⟩,
    ⟨A17,tagH,3*a+k+((3+2*m)+1)⟩,
    ⟨A18,tagU,2*a+k+((3+2*m)+1)⟩]

def centerA (a k : Nat) : Nat → List Tile
  | 0 => ⟨A19,branch,0⟩::[
    ⟨A28,tagQ,3*a+(3)⟩,
    ⟨A29,tagD,2*a+(3)⟩,
    ⟨A30,tagH,3*a+k+(3)⟩,
    ⟨A31,tagN,2*a+k+(3)⟩,
    ⟨A32,tagQ,3*a+(2)⟩,
    ⟨A33,tagV,2*a+(2)⟩,
    ⟨A34,tagH,3*a+k+(2)⟩,
    ⟨A35,tagU,2*a+k+(2)⟩,
    ⟨A36,tagQ,3*a+(1)⟩,
    ⟨A37,tagD,2*a+(1)⟩,
    ⟨A38,tagH,3*a+k+(1)⟩,
    ⟨A39,tagN,2*a+k+(1)⟩,
    ⟨A40,tagX,2*a⟩,
    ⟨A41,tagO,3*a⟩,
    ⟨A42,tagZ,4*a⟩]
  | m+1 => ⟨A19,branch,1⟩::([
    ⟨A20,tagQ,3*a+((3+2*m)+2)⟩,
    ⟨A21,tagD,2*a+((3+2*m)+2)⟩,
    ⟨A22,tagH,3*a+k+((3+2*m)+2)⟩,
    ⟨A23,tagN,2*a+k+((3+2*m)+2)⟩,
    ⟨A24,tagQ,3*a+((3+2*m)+1)⟩,
    ⟨A25,tagV,2*a+((3+2*m)+1)⟩,
    ⟨A26,tagH,3*a+k+((3+2*m)+1)⟩,
    ⟨A27,tagU,2*a+k+((3+2*m)+1)⟩] ++ centerA a k m)

def full (a k n r m : Nat) := prefixA a n r ++ (topA a k m ++ centerA a k m)

theorem leadStep : Seq P1 B1 [
    ⟨A1,tagS,3*a+(n+(1+2*r+2))⟩,
    ⟨A2,tagR,2*a+(n+(1+2*r+2))⟩,
    ⟨A3,tagS,3*a+(n+(1+2*r+1))⟩,
    ⟨A4,tagR,2*a+(n+(1+2*r+1))⟩]
    (tail a (n+(1+2*r+2)) ++ tail a (n+(1+2*r+1))) P0 B0 :=
    bitAt E1 H1 Crest.tagS_code rfl (3*a+(n+(1+2*r+2))) <|
    bitAt E2 H2 Crest.tagR_code rfl (2*a+(n+(1+2*r+2))) <|
    bitAt E3 H3 Crest.tagS_code rfl (3*a+(n+(1+2*r+1))) <|
    bitAt E4 H4 Crest.tagR_code rfl (2*a+(n+(1+2*r+1))) <|
    Arch.empty

theorem lead (a n r : Nat) :
    Seq P0 B0 (prefixA a n r) (extra a n (1+2*r)) P7 B7 := by
  induction r with
  | zero =>
    exact (exitAt E0 H0).append (bitAt E5 H5 Crest.tagS_code rfl (3*a+(n+1))
      (bitAt E6 H6 Crest.tagR_code rfl (2*a+(n+1)) Arch.empty))
  | succ r ih =>
    have h := (loopAt E0 H0).append ((leadStep (a:=a) (n:=n) (r:=r)).append ih)
    rw [show 1+2*(r+1)=1+2*r+2 by omega,extra,extra]
    simpa only [prefixA,List.append_assoc,List.singleton_append,List.nil_append] using h

theorem cap (a k m : Nat) :
    Seq P7 B7 (topA a k m)
      (row a k ((3+2*m)+3) ++ (row a k ((3+2*m)+2) ++ (row a k ((3+2*m)+1) ))) P19 B19 := by
  have e1 : odd ((3+2*m)+1)=false := by unfold odd; simp [show ((3+2*m)+1)%2=0 by omega]
  have e2 : odd ((3+2*m)+2)=true := by unfold odd; simp [show ((3+2*m)+2)%2=1 by omega]
  have e3 : odd ((3+2*m)+3)=false := by unfold odd; simp [show ((3+2*m)+3)%2=0 by omega]
  simp only [row,e1,e2,e3,↓reduceIte]
  exact
    bitAt E7 H7 Crest.tagQ_code rfl (3*a+((3+2*m)+3)) <|
    bitAt E8 H8 Crest.tagV_code rfl (2*a+((3+2*m)+3)) <|
    bitAt E9 H9 Crest.tagH_code rfl (3*a+k+((3+2*m)+3)) <|
    bitAt E10 H10 Crest.tagU_code rfl (2*a+k+((3+2*m)+3)) <|
    bitAt E11 H11 Crest.tagQ_code rfl (3*a+((3+2*m)+2)) <|
    bitAt E12 H12 Crest.tagD_code rfl (2*a+((3+2*m)+2)) <|
    bitAt E13 H13 Crest.tagH_code rfl (3*a+k+((3+2*m)+2)) <|
    bitAt E14 H14 Crest.tagN_code rfl (2*a+k+((3+2*m)+2)) <|
    bitAt E15 H15 Crest.tagQ_code rfl (3*a+((3+2*m)+1)) <|
    bitAt E16 H16 Crest.tagV_code rfl (2*a+((3+2*m)+1)) <|
    bitAt E17 H17 Crest.tagH_code rfl (3*a+k+((3+2*m)+1)) <|
    bitAt E18 H18 Crest.tagU_code rfl (2*a+k+((3+2*m)+1)) <|
    Arch.empty

theorem endLoop (a k m : Nat) : Seq P20 B20 [
    ⟨A20,tagQ,3*a+((3+2*m)+2)⟩,
    ⟨A21,tagD,2*a+((3+2*m)+2)⟩,
    ⟨A22,tagH,3*a+k+((3+2*m)+2)⟩,
    ⟨A23,tagN,2*a+k+((3+2*m)+2)⟩,
    ⟨A24,tagQ,3*a+((3+2*m)+1)⟩,
    ⟨A25,tagV,2*a+((3+2*m)+1)⟩,
    ⟨A26,tagH,3*a+k+((3+2*m)+1)⟩,
    ⟨A27,tagU,2*a+k+((3+2*m)+1)⟩]
    (row a k ((3+2*m)+2) ++ row a k ((3+2*m)+1)) P19 B19 := by
  have e1 : odd ((3+2*m)+1)=false := by unfold odd; simp [show ((3+2*m)+1)%2=0 by omega]
  have e2 : odd ((3+2*m)+2)=true := by unfold odd; simp [show ((3+2*m)+2)%2=1 by omega]
  simp only [row,e1,e2,↓reduceIte]
  exact
    bitAt E20 H20 Crest.tagQ_code rfl (3*a+((3+2*m)+2)) <|
    bitAt E21 H21 Crest.tagD_code rfl (2*a+((3+2*m)+2)) <|
    bitAt E22 H22 Crest.tagH_code rfl (3*a+k+((3+2*m)+2)) <|
    bitAt E23 H23 Crest.tagN_code rfl (2*a+k+((3+2*m)+2)) <|
    bitAt E24 H24 Crest.tagQ_code rfl (3*a+((3+2*m)+1)) <|
    bitAt E25 H25 Crest.tagV_code rfl (2*a+((3+2*m)+1)) <|
    bitAt E26 H26 Crest.tagH_code rfl (3*a+k+((3+2*m)+1)) <|
    bitAt E27 H27 Crest.tagU_code rfl (2*a+k+((3+2*m)+1)) <|
    Arch.empty

theorem core (a k m : Nat) :
    Seq P19 B19 (centerA a k m) (below a k (3+2*m)) P43 B43 := by
  induction m with
  | zero =>
    exact (exitAt E19 H19).append <|
      bitAt E28 H28 Crest.tagQ_code rfl (3*a+(3)) <|
      bitAt E29 H29 Crest.tagD_code rfl (2*a+(3)) <|
      bitAt E30 H30 Crest.tagH_code rfl (3*a+k+(3)) <|
      bitAt E31 H31 Crest.tagN_code rfl (2*a+k+(3)) <|
      bitAt E32 H32 Crest.tagQ_code rfl (3*a+(2)) <|
      bitAt E33 H33 Crest.tagV_code rfl (2*a+(2)) <|
      bitAt E34 H34 Crest.tagH_code rfl (3*a+k+(2)) <|
      bitAt E35 H35 Crest.tagU_code rfl (2*a+k+(2)) <|
      bitAt E36 H36 Crest.tagQ_code rfl (3*a+(1)) <|
      bitAt E37 H37 Crest.tagD_code rfl (2*a+(1)) <|
      bitAt E38 H38 Crest.tagH_code rfl (3*a+k+(1)) <|
      bitAt E39 H39 Crest.tagN_code rfl (2*a+k+(1)) <|
      bitAt E40 H40 Crest.tagX_code rfl (2*a) <|
      bitAt E41 H41 Crest.tagO_code rfl (3*a) <|
      bitAt E42 H42 Crest.tagZ_code rfl (4*a) <|
      Arch.empty
  | succ m ih =>
    have h:=(loopAt E19 H19).append ((endLoop a k m).append ih)
    rw [show 3+2*(m+1)=3+2*m+2 by omega,below,below]
    simpa only [centerA,List.append_assoc,List.singleton_append,List.nil_append] using h

theorem certify (kn : n+(1+2*r)=k) (nm : 3+2*m+3=n) :
    Certified a k n (full a k n r m) := by
  have h := ((lead a n r).append ((cap a k m).append (core a k m))).done Crest.finish endB
  refine ⟨P0,B0,?_,Crest.start,initial⟩
  have e : below a k n = row a k ((3+2*m)+3) ++ row a k ((3+2*m)+2) ++ row a k ((3+2*m)+1) ++ below a k (3+2*m) := by
    rw [←nm,below,below,below]
    simp only [List.append_assoc]
  rw [line,e,show k-n=1+2*r by omega,full]
  simpa only [List.append_assoc] using h
#print axioms certify
end
end Current.Wide.Arch.CrestWord

