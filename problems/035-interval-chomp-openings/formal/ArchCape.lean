import ArchGame
import WCapeWatch
import WCapeT0
import WCapeT1
import WCapeT112
import WCapeT141
import WCapeT171
import WCapeT197
import WCapeT2
import WCapeT222
import WCapeT252
import WCapeT266
import WCapeT275
import WCapeT283
import WCapeT290
import WCapeT297
import WCapeT3
import WCapeT300
import WCapeT302
import WCapeT304
import WCapeT305
import WCapeT306
import WCapeT34
import WCapeT4
import WCapeT64
import WCapeT88
set_option maxRecDepth 4000
namespace Current.Wide.Arch.CapeWord
noncomputable section
variable {a c k n i j m r : Nat}
open Pins Cape
def prefixA (a n : Nat) : Nat → List Tile
  | 0 => [⟨A0,branch,0⟩]
  | r+1 => ⟨A0,branch,1⟩::([
    ⟨A1,tagS,3*a+(n+(0+2*r+2))⟩,
    ⟨A2,tagR,2*a+(n+(0+2*r+2))⟩,
    ⟨A3,tagS,3*a+(n+(0+2*r+1))⟩,
    ⟨A4,tagR,2*a+(n+(0+2*r+1))⟩] ++ prefixA a n r)

def topA (a k m : Nat) : List Tile := [
    ⟨A5,tagQ,3*a+((3+2*m)+4)⟩,
    ⟨A6,tagD,2*a+((3+2*m)+4)⟩,
    ⟨A7,tagH,3*a+k+((3+2*m)+4)⟩,
    ⟨A8,tagN,2*a+k+((3+2*m)+4)⟩,
    ⟨A9,tagQ,3*a+((3+2*m)+3)⟩,
    ⟨A10,tagV,2*a+((3+2*m)+3)⟩,
    ⟨A11,tagH,3*a+k+((3+2*m)+3)⟩,
    ⟨A12,tagU,2*a+k+((3+2*m)+3)⟩,
    ⟨A13,tagQ,3*a+((3+2*m)+2)⟩,
    ⟨A14,tagD,2*a+((3+2*m)+2)⟩,
    ⟨A15,tagH,3*a+k+((3+2*m)+2)⟩,
    ⟨A16,tagN,2*a+k+((3+2*m)+2)⟩,
    ⟨A17,tagQ,3*a+((3+2*m)+1)⟩,
    ⟨A18,tagV,2*a+((3+2*m)+1)⟩,
    ⟨A19,tagH,3*a+k+((3+2*m)+1)⟩,
    ⟨A20,tagU,2*a+k+((3+2*m)+1)⟩]

def centerA (a k : Nat) : Nat → List Tile
  | 0 => ⟨A21,branch,0⟩::[
    ⟨A30,tagQ,3*a+(3)⟩,
    ⟨A31,tagD,2*a+(3)⟩,
    ⟨A32,tagH,3*a+k+(3)⟩,
    ⟨A33,tagN,2*a+k+(3)⟩,
    ⟨A34,tagQ,3*a+(2)⟩,
    ⟨A35,tagV,2*a+(2)⟩,
    ⟨A36,tagH,3*a+k+(2)⟩,
    ⟨A37,tagU,2*a+k+(2)⟩,
    ⟨A38,tagQ,3*a+(1)⟩,
    ⟨A39,tagD,2*a+(1)⟩,
    ⟨A40,tagH,3*a+k+(1)⟩,
    ⟨A41,tagN,2*a+k+(1)⟩,
    ⟨A42,tagX,2*a⟩,
    ⟨A43,tagO,3*a⟩,
    ⟨A44,tagZ,4*a⟩]
  | m+1 => ⟨A21,branch,1⟩::([
    ⟨A22,tagQ,3*a+((3+2*m)+2)⟩,
    ⟨A23,tagD,2*a+((3+2*m)+2)⟩,
    ⟨A24,tagH,3*a+k+((3+2*m)+2)⟩,
    ⟨A25,tagN,2*a+k+((3+2*m)+2)⟩,
    ⟨A26,tagQ,3*a+((3+2*m)+1)⟩,
    ⟨A27,tagV,2*a+((3+2*m)+1)⟩,
    ⟨A28,tagH,3*a+k+((3+2*m)+1)⟩,
    ⟨A29,tagU,2*a+k+((3+2*m)+1)⟩] ++ centerA a k m)

def full (a k n r m : Nat) := prefixA a n r ++ (topA a k m ++ centerA a k m)

theorem leadStep : Seq P1 B1 [
    ⟨A1,tagS,3*a+(n+(0+2*r+2))⟩,
    ⟨A2,tagR,2*a+(n+(0+2*r+2))⟩,
    ⟨A3,tagS,3*a+(n+(0+2*r+1))⟩,
    ⟨A4,tagR,2*a+(n+(0+2*r+1))⟩]
    (tail a (n+(0+2*r+2)) ++ tail a (n+(0+2*r+1))) P0 B0 :=
    bitAt E1 H1 Crest.tagS_code rfl (3*a+(n+(0+2*r+2))) <|
    bitAt E2 H2 Crest.tagR_code rfl (2*a+(n+(0+2*r+2))) <|
    bitAt E3 H3 Crest.tagS_code rfl (3*a+(n+(0+2*r+1))) <|
    bitAt E4 H4 Crest.tagR_code rfl (2*a+(n+(0+2*r+1))) <|
    Arch.empty

theorem lead (a n r : Nat) :
    Seq P0 B0 (prefixA a n r) (extra a n (0+2*r)) P5 B5 := by
  induction r with
  | zero =>
    exact exitAt E0 H0
  | succ r ih =>
    have h := (loopAt E0 H0).append ((leadStep (a:=a) (n:=n) (r:=r)).append ih)
    rw [show 0+2*(r+1)=0+2*r+2 by omega,extra,extra]
    simpa only [prefixA,List.append_assoc,List.singleton_append,List.nil_append] using h

theorem cap (a k m : Nat) :
    Seq P5 B5 (topA a k m)
      (row a k ((3+2*m)+4) ++ (row a k ((3+2*m)+3) ++ (row a k ((3+2*m)+2) ++ (row a k ((3+2*m)+1) )))) P21 B21 := by
  have e1 : odd ((3+2*m)+1)=false := by unfold odd; simp [show ((3+2*m)+1)%2=0 by omega]
  have e2 : odd ((3+2*m)+2)=true := by unfold odd; simp [show ((3+2*m)+2)%2=1 by omega]
  have e3 : odd ((3+2*m)+3)=false := by unfold odd; simp [show ((3+2*m)+3)%2=0 by omega]
  have e4 : odd ((3+2*m)+4)=true := by unfold odd; simp [show ((3+2*m)+4)%2=1 by omega]
  simp only [row,e1,e2,e3,e4,↓reduceIte]
  exact
    bitAt E5 H5 Crest.tagQ_code rfl (3*a+((3+2*m)+4)) <|
    bitAt E6 H6 Crest.tagD_code rfl (2*a+((3+2*m)+4)) <|
    bitAt E7 H7 Crest.tagH_code rfl (3*a+k+((3+2*m)+4)) <|
    bitAt E8 H8 Crest.tagN_code rfl (2*a+k+((3+2*m)+4)) <|
    bitAt E9 H9 Crest.tagQ_code rfl (3*a+((3+2*m)+3)) <|
    bitAt E10 H10 Crest.tagV_code rfl (2*a+((3+2*m)+3)) <|
    bitAt E11 H11 Crest.tagH_code rfl (3*a+k+((3+2*m)+3)) <|
    bitAt E12 H12 Crest.tagU_code rfl (2*a+k+((3+2*m)+3)) <|
    bitAt E13 H13 Crest.tagQ_code rfl (3*a+((3+2*m)+2)) <|
    bitAt E14 H14 Crest.tagD_code rfl (2*a+((3+2*m)+2)) <|
    bitAt E15 H15 Crest.tagH_code rfl (3*a+k+((3+2*m)+2)) <|
    bitAt E16 H16 Crest.tagN_code rfl (2*a+k+((3+2*m)+2)) <|
    bitAt E17 H17 Crest.tagQ_code rfl (3*a+((3+2*m)+1)) <|
    bitAt E18 H18 Crest.tagV_code rfl (2*a+((3+2*m)+1)) <|
    bitAt E19 H19 Crest.tagH_code rfl (3*a+k+((3+2*m)+1)) <|
    bitAt E20 H20 Crest.tagU_code rfl (2*a+k+((3+2*m)+1)) <|
    Arch.empty

theorem endLoop (a k m : Nat) : Seq P22 B22 [
    ⟨A22,tagQ,3*a+((3+2*m)+2)⟩,
    ⟨A23,tagD,2*a+((3+2*m)+2)⟩,
    ⟨A24,tagH,3*a+k+((3+2*m)+2)⟩,
    ⟨A25,tagN,2*a+k+((3+2*m)+2)⟩,
    ⟨A26,tagQ,3*a+((3+2*m)+1)⟩,
    ⟨A27,tagV,2*a+((3+2*m)+1)⟩,
    ⟨A28,tagH,3*a+k+((3+2*m)+1)⟩,
    ⟨A29,tagU,2*a+k+((3+2*m)+1)⟩]
    (row a k ((3+2*m)+2) ++ row a k ((3+2*m)+1)) P21 B21 := by
  have e1 : odd ((3+2*m)+1)=false := by unfold odd; simp [show ((3+2*m)+1)%2=0 by omega]
  have e2 : odd ((3+2*m)+2)=true := by unfold odd; simp [show ((3+2*m)+2)%2=1 by omega]
  simp only [row,e1,e2,↓reduceIte]
  exact
    bitAt E22 H22 Crest.tagQ_code rfl (3*a+((3+2*m)+2)) <|
    bitAt E23 H23 Crest.tagD_code rfl (2*a+((3+2*m)+2)) <|
    bitAt E24 H24 Crest.tagH_code rfl (3*a+k+((3+2*m)+2)) <|
    bitAt E25 H25 Crest.tagN_code rfl (2*a+k+((3+2*m)+2)) <|
    bitAt E26 H26 Crest.tagQ_code rfl (3*a+((3+2*m)+1)) <|
    bitAt E27 H27 Crest.tagV_code rfl (2*a+((3+2*m)+1)) <|
    bitAt E28 H28 Crest.tagH_code rfl (3*a+k+((3+2*m)+1)) <|
    bitAt E29 H29 Crest.tagU_code rfl (2*a+k+((3+2*m)+1)) <|
    Arch.empty

theorem core (a k m : Nat) :
    Seq P21 B21 (centerA a k m) (below a k (3+2*m)) P45 B45 := by
  induction m with
  | zero =>
    exact (exitAt E21 H21).append <|
      bitAt E30 H30 Crest.tagQ_code rfl (3*a+(3)) <|
      bitAt E31 H31 Crest.tagD_code rfl (2*a+(3)) <|
      bitAt E32 H32 Crest.tagH_code rfl (3*a+k+(3)) <|
      bitAt E33 H33 Crest.tagN_code rfl (2*a+k+(3)) <|
      bitAt E34 H34 Crest.tagQ_code rfl (3*a+(2)) <|
      bitAt E35 H35 Crest.tagV_code rfl (2*a+(2)) <|
      bitAt E36 H36 Crest.tagH_code rfl (3*a+k+(2)) <|
      bitAt E37 H37 Crest.tagU_code rfl (2*a+k+(2)) <|
      bitAt E38 H38 Crest.tagQ_code rfl (3*a+(1)) <|
      bitAt E39 H39 Crest.tagD_code rfl (2*a+(1)) <|
      bitAt E40 H40 Crest.tagH_code rfl (3*a+k+(1)) <|
      bitAt E41 H41 Crest.tagN_code rfl (2*a+k+(1)) <|
      bitAt E42 H42 Crest.tagX_code rfl (2*a) <|
      bitAt E43 H43 Crest.tagO_code rfl (3*a) <|
      bitAt E44 H44 Crest.tagZ_code rfl (4*a) <|
      Arch.empty
  | succ m ih =>
    have h:=(loopAt E21 H21).append ((endLoop a k m).append ih)
    rw [show 3+2*(m+1)=3+2*m+2 by omega,below,below]
    simpa only [centerA,List.append_assoc,List.singleton_append,List.nil_append] using h

theorem certify (kn : n+(0+2*r)=k) (nm : 3+2*m+4=n) :
    Certified a k n (full a k n r m) := by
  have h := ((lead a n r).append ((cap a k m).append (core a k m))).done Cape.finish endB
  refine ⟨P0,B0,?_,Cape.start,initial⟩
  have e : below a k n = row a k ((3+2*m)+4) ++ row a k ((3+2*m)+3) ++ row a k ((3+2*m)+2) ++ row a k ((3+2*m)+1) ++ below a k (3+2*m) := by
    rw [←nm,below,below,below,below]
    simp only [List.append_assoc]
  rw [line,e,show k-n=0+2*r by omega,full]
  simpa only [List.append_assoc] using h
#print axioms certify
end
end Current.Wide.Arch.CapeWord

