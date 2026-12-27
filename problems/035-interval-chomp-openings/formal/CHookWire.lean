import CHookWord
import CHookWatch
import CHookStep0
import CHookStep1
import CHookStep2
import CHookStep3
import CHookStep4
import CHookStep5
import CHookStep6
namespace Current.Hook
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}
open Watch Bell

set_option maxHeartbeats 600000
def pageAt (i : Nat) := if i=3 then P23 else if i=5 then P32 else P41
def bookAt (i : Nat) := if i=3 then B23 else if i=5 then B32 else B41
def sunAt (i : Nat) := if i=3 then 137 else if i=5 then 147 else 148

theorem tailOk : Certified P50 B50 29 (tail a p i) := by
  exact
    nextSite (i:=29) (j:=18) E50 H50 rfl (by decide +kernel) (by decide +kernel) <|
    nextSite (i:=18) (j:=10) E51 H51 rfl (by decide +kernel) (by decide +kernel) <|
    nextSite (i:=10) (j:=6) E52 H52 rfl (by decide +kernel) (by decide +kernel) <|
    nextSite (i:=6) (j:=2) E53 H53 rfl (by decide +kernel) (by decide +kernel) <|
    nextSite (i:=2) (j:=1) E54 H54 rfl (by decide +kernel) (by decide +kernel) <|
    ⟨.stop finish,.stop endB,rfl⟩

theorem mainOk (lo : 3≤i) (ev : i%2=1) :
    Certified (pageAt i) (bookAt i) (sunAt i) (rest a p i n) := by
  induction n generalizing i with
  | zero =>
    rcases (show i=3 ∨ i=5 ∨ 7≤i by omega) with rfl|rfl|h
    · exact halt (i:=137) (j:=29) E23 H23 (by decide +kernel) <| tailOk
    · exact halt (i:=147) (j:=29) E32 H32 (by decide +kernel) <| tailOk
    simp only [rest,pageAt,bookAt,sunAt,forkAt,ite_eq_right (show i≠3 by omega),
      ite_eq_right (show i≠5 by omega)]
    exact halt (i:=148) (j:=29) E41 H41 (by decide +kernel) <| tailOk
  | succ n ih =>
    rcases (show i=3 ∨ i=5 ∨ 7≤i by omega) with rfl|rfl|h
    · exact loop (i:=137) (j:=137) E23 H23 (by decide +kernel) <|
        nextSite (i:=137) (j:=142) E24 H24 rfl (by decide +kernel) (by decide +kernel) <|
        nextSite (i:=142) (j:=151) E25 H25 rfl (by decide +kernel) (by decide +kernel) <|
        nextSite (i:=151) (j:=161) E26 H26 rfl (by decide +kernel) (by decide +kernel) <|
        nextSite (i:=161) (j:=161) E27 H27 rfl (by decide +kernel) (by decide +kernel) <|
        nextSite (i:=161) (j:=154) E28 H28 rfl (by decide +kernel) (by decide +kernel) <|
        nextSite (i:=154) (j:=148) E29 H29 rfl (by decide +kernel) (by decide +kernel) <|
        nextSite (i:=148) (j:=147) E30 H30 rfl (by decide +kernel) (by decide +kernel) <|
        nextSite (i:=147) (j:=147) E31 H31 rfl (by decide +kernel) (by decide +kernel) <|
        ih (i:=5) (by decide) (by decide)
    · exact loop (i:=147) (j:=147) E32 H32 (by decide +kernel) <|
        nextSite (i:=147) (j:=152) E33 H33 rfl (by decide +kernel) (by decide +kernel) <|
        nextSite (i:=152) (j:=161) E34 H34 rfl (by decide +kernel) (by decide +kernel) <|
        nextSite (i:=161) (j:=172) E35 H35 rfl (by decide +kernel) (by decide +kernel) <|
        nextSite (i:=172) (j:=172) E36 H36 rfl (by decide +kernel) (by decide +kernel) <|
        nextSite (i:=172) (j:=158) E37 H37 rfl (by decide +kernel) (by decide +kernel) <|
        nextSite (i:=158) (j:=149) E38 H38 rfl (by decide +kernel) (by decide +kernel) <|
        nextSite (i:=149) (j:=148) E39 H39 rfl (by decide +kernel) (by decide +kernel) <|
        nextSite (i:=148) (j:=148) E40 H40 rfl (by decide +kernel) (by decide +kernel) <|
        ih (i:=7) (by decide) (by decide)
    have z := ih (i:=i+2) (by omega) (by omega)
    simp only [rest,block,pageAt,bookAt,sunAt,forkAt,ite_eq_right (show i≠3 by omega),
      ite_eq_right (show i≠5 by omega),ite_eq_right (show i+2≠3 by omega),
      ite_eq_right (show i+2≠5 by omega)] at z ⊢
    exact loop (i:=148) (j:=148) E41 H41 (by decide +kernel) <|
      nextSite (i:=148) (j:=152) E42 H42 rfl (by decide +kernel) (by decide +kernel) <|
      nextSite (i:=152) (j:=161) E43 H43 rfl (by decide +kernel) (by decide +kernel) <|
      nextSite (i:=161) (j:=172) E44 H44 rfl (by decide +kernel) (by decide +kernel) <|
      nextSite (i:=172) (j:=172) E45 H45 rfl (by decide +kernel) (by decide +kernel) <|
      nextSite (i:=172) (j:=158) E46 H46 rfl (by decide +kernel) (by decide +kernel) <|
      nextSite (i:=158) (j:=149) E47 H47 rfl (by decide +kernel) (by decide +kernel) <|
      nextSite (i:=149) (j:=148) E48 H48 rfl (by decide +kernel) (by decide +kernel) <|
      nextSite (i:=148) (j:=148) E49 H49 rfl (by decide +kernel) (by decide +kernel) <|
      z

theorem certified : Certified P0 B0 3 (word a p n) := by
  exact
    nextSite (i:=3) (j:=5) E0 H0 rfl (by decide +kernel) (by decide +kernel) <|
    nextSite (i:=5) (j:=7) E1 H1 rfl (by decide +kernel) (by decide +kernel) <|
    nextSite (i:=7) (j:=12) E2 H2 rfl (by decide +kernel) (by decide +kernel) <|
    nextSite (i:=12) (j:=18) E3 H3 rfl (by decide +kernel) (by decide +kernel) <|
    nextSite (i:=18) (j:=22) E4 H4 rfl (by decide +kernel) (by decide +kernel) <|
    nextSite (i:=22) (j:=18) E5 H5 rfl (by decide +kernel) (by decide +kernel) <|
    nextSite (i:=18) (j:=26) E6 H6 rfl (by decide +kernel) (by decide +kernel) <|
    nextSite (i:=26) (j:=26) E7 H7 rfl (by decide +kernel) (by decide +kernel) <|
    nextSite (i:=26) (j:=35) E8 H8 rfl (by decide +kernel) (by decide +kernel) <|
    nextSite (i:=35) (j:=41) E9 H9 rfl (by decide +kernel) (by decide +kernel) <|
    nextSite (i:=41) (j:=41) E10 H10 rfl (by decide +kernel) (by decide +kernel) <|
    nextSite (i:=41) (j:=51) E11 H11 rfl (by decide +kernel) (by decide +kernel) <|
    nextSite (i:=51) (j:=65) E12 H12 rfl (by decide +kernel) (by decide +kernel) <|
    nextSite (i:=65) (j:=71) E13 H13 rfl (by decide +kernel) (by decide +kernel) <|
    nextSite (i:=71) (j:=71) E14 H14 rfl (by decide +kernel) (by decide +kernel) <|
    nextSite (i:=71) (j:=88) E15 H15 rfl (by decide +kernel) (by decide +kernel) <|
    nextSite (i:=88) (j:=108) E16 H16 rfl (by decide +kernel) (by decide +kernel) <|
    nextSite (i:=108) (j:=118) E17 H17 rfl (by decide +kernel) (by decide +kernel) <|
    nextSite (i:=118) (j:=118) E18 H18 rfl (by decide +kernel) (by decide +kernel) <|
    nextSite (i:=118) (j:=125) E19 H19 rfl (by decide +kernel) (by decide +kernel) <|
    nextSite (i:=125) (j:=131) E20 H20 rfl (by decide +kernel) (by decide +kernel) <|
    nextSite (i:=131) (j:=137) E21 H21 rfl (by decide +kernel) (by decide +kernel) <|
    nextSite (i:=137) (j:=137) E22 H22 rfl (by decide +kernel) (by decide +kernel) <|
    mainOk (i:=3) (by decide) (by decide)
#print axioms certified

end
end Current.Hook
