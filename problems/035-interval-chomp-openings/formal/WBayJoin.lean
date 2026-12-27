import WBayStart
import WBayHoles
import WBayRepeat
import WBaySmall
namespace Current.Wide.Bay
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m e : Nat} {P Q : Pos} {l : List Ink}

theorem ending (r m : Nat) (hp : p=2*r+4+(4+2*m)) (b : 2*a+p≤u+3) (z : u+2≤2*a+p) :
    Route (pg r) (book r) (gate r) (rank r)
      (band a p u (2*r+4) (4+2*m)) (fun P=>rest a p (2*r+4) P (m+2))
      P102 B102 Z102 1 := by
  induction m generalizing r with
  | zero =>
    change Route _ _ _ _ (band a p u (2*r+4) 4) (four a p (2*r+4)) _ _ _ _
    by_cases h : u+2=2*a+p
    · rw [hole42 (by omega)];exact last2 r
    rw [hole43 (by omega)];exact last3 r
  | succ m ih =>
    have h := (pair r (a:=a) (p:=p)).glueWith (ih (r+1) (by omega))
    unfold glue two at h
    rw [show 4+2*(m+1)=2+(4+2*m) by omega,bandApp,untouched (by omega),
      show 2*r+4+2=2*(r+1)+4 by omega]
    have e (P : Pos) : rest a p (2*r+4) P (m+1+2) =
        ⟨.fork (Fan.forkAt (2*r+4)),true⟩ :: (game a p (2*r+4) P ++ rest a p (2*r+4+2) P (m+2)) := rfl
    simp only [e,show 2*r+4+2=2*(r+1)+4 by omega]
    simpa only [List.cons_append] using h

theorem finalSide (b : 2*a+p≤u+3) (z : u+2≤2*a+p) (hp : 4+2*k=p) :
    Route P55 B55 Z55 167 (band a p u 0 p) (fun P=>early a p P ++ rest a p 4 P k)
      P102 B102 Z102 1 := by
  match k with
  | 0 =>
    have e : p=4 := by omega
    by_cases h : u+2=2*a+p
    · subst p;rw [hole42 (by omega)];exact small42
    subst p;rw [hole43 (by omega)];exact small43
  | 1 =>
    have e : p=6 := by omega
    by_cases h : u+2=2*a+p
    · subst p;rw [hole62 (by omega)];exact small62
    subst p;rw [hole63 (by omega)];exact small63
  | m+2 =>
    have h := (standard (a:=a) (p:=p)).glueWith (ending 0 m (by omega) b z)
    unfold glue at h
    rw [show band a p u 0 p = band a p u 0 (4+(4+2*m)) by rw [show 4+(4+2*m)=p by omega],
      bandApp (j:=4),clean4 (by omega)]
    exact h

theorem certificate (s : Size a p n g) (b : 2*a+p≤u+3) (z : u+2≤2*a+p) (hp : 4+2*k=p) :
    Bundle P0 B0 Z0 3 (tape a p n g u) (script a p n k) := by
  have q := ((mainSide s).glueWith (finalSide b z hp)).done finish stop endZ
  unfold glue at q
  have h : (script a p n k) = fun P=>reads p P 0 n ++ (headers a P ++ (early a p P ++ rest a p 4 P k)) := rfl
  rw [h,tape]
  simpa only [List.append_assoc] using q
#print axioms certificate
end
end Current.Wide.Bay

