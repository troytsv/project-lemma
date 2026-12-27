import CFanWord
import CFanStep0
import CFanStep1
import CFanStep2
import CFanStep3
import CFanStep4
import CFanStep5
import CFanStep6
import CFanStep7
import CFanStep8
import CFanStep9
import CFanStep10
import CFanStep11
import CFanStep12
import CFanStep13
import CFanStep14
import CFanStep15
import CFanStep16
import CFanStep17
import CFanStep18
import CFanStep19
import CFanStep20
import CFanStep21
import CFanStep22
import CFanStep23
import CFanStep24
import CFanStep25
import CFanStep26
import CFanStep27
import CFanStep28
import CFanStep29
import CFanStep30
import CFanStep31
import CFanStep32
import CFanStep33
import CFanStep34
import CFanStep35
import CFanStep36
import CFanStep37
import CFanStep38
import CFanStep39
import CFanStep40
import CFanStep41
namespace Current.Fan
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}

private theorem go {A d L S x w} (h : Edge A d L S S) 
    (v : Wired S w) : Wired L (⟨A,d,x⟩::w) :=
  .more h (by intro b _; cases b <;> exact v)

private theorem halt {A L Y} (h : Edge A branch L P73 Y) :
    Wired L [⟨A,branch,0⟩,⟨A73,tagO,p⟩] := by
  refine .more h ?_
  intro b t
  have v : b=false := t rfl
  subst b; exact go E73 (.stop finish)

private theorem again {A L Y w} (h : Edge A branch L P73 Y) 
    (v : Wired Y w) : Wired L (⟨A,branch,1⟩::w) := by
  refine .more h ?_
  intro b t
  have d : b=true := t rfl
  subst b; exact v

theorem wiredRest (lo : 4≤i) (ev : i%2=0) : Wired (pageAt i) (rest a p i n) := by
  induction n generalizing i with
  | zero =>
    rcases (show i=4 ∨ i=6 ∨ i=8 ∨ 10≤i by omega) with rfl|rfl|rfl|h
    · exact halt E29
    · exact halt E40
    · exact halt E51
    simp only [rest,forkAt,pageAt,ite_eq_right (show i≠4 by omega),
      ite_eq_right (show i≠6 by omega),ite_eq_right (show i≠8 by omega)]
    exact halt E62
  | succ n ih =>
    rcases (show i=4 ∨ i=6 ∨ i=8 ∨ 10≤i by omega) with h|h|h|h
    · subst i
      apply again E29
      exact go E30 <| go E31 <| go E32 <| go E33 <| go E34 <|
        go E35 <| go E36 <| go E37 <| go E38 <| go E39 <| ih (i:=6) (by decide) (by decide)
    · subst i
      apply again E40
      exact go E41 <| go E42 <| go E43 <| go E44 <| go E45 <|
        go E46 <| go E47 <| go E48 <| go E49 <| go E50 <| ih (i:=8) (by decide) (by decide)
    · subst i
      apply again E51
      exact go E52 <| go E53 <| go E54 <| go E55 <| go E56 <|
        go E57 <| go E58 <| go E59 <| go E60 <| go E61 <| ih (i:=10) (by decide) (by decide)
    have k := ih (i:=i+2) (by omega) (by omega)
    simp only [pageAt,ite_eq_right (show i+2≠4 by omega), ite_eq_right (show i+2≠6 by omega),
      ite_eq_right (show i+2≠8 by omega)] at k
    simp only [rest,forkAt,pageAt,block,ite_eq_right (show i≠4 by omega),
      ite_eq_right (show i≠6 by omega),ite_eq_right (show i≠8 by omega)]
    apply again E62
    exact go E63 <| go E64 <| go E65 <| go E66 <| go E67 <|
      go E68 <| go E69 <| go E70 <| go E71 <| go E72 <| k

theorem wired : Wired P0 (word a p n) := by
  exact go E0 <| go E1 <| go E2 <| go E3 <| go E4 <| go E5 <| go E6 <| go E7 <| go E8 <|
    go E9 <| go E10 <| go E11 <| go E12 <| go E13 <|
    go E14 <| go E15 <| go E16 <| go E17 <| go E18 <|
    go E19 <| go E20 <| go E21 <| go E22 <| go E23 <|
    go E24 <| go E25 <| go E26 <| go E27 <| go E28 <|
    wiredRest (i:=4) (by decide) (by decide)
#print axioms wired

end
end Current.Fan
