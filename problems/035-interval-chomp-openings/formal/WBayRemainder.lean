import WBaySteer
namespace Current.Wide.Bay
open Interval Pins
noncomputable section
variable {a p n g i j k h t r u v x y z b m e : Nat} {P Q : Pos} {l : List Ink}

open Lens

def early (a p : Nat) (P : Pos) :=
    chunk a p P 0 Fan.A9 Fan.A10 Fan.A11 Fan.A12 Fan.A13 ++
    chunk a p P 1 Fan.A14 Fan.A15 Fan.A16 Fan.A17 Fan.A18 ++
    chunk a p P 2 Fan.A19 Fan.A20 Fan.A21 Fan.A22 Fan.A23 ++
    chunk a p P 3 Fan.A24 Fan.A25 Fan.A26 Fan.A27 Fan.A28

def game (a p i : Nat) (P : Pos) : Script :=
  if i=4 then chunk a p P i Fan.A30 Fan.A31 Fan.A32 Fan.A33 Fan.A34 ++
    chunk a p P (i+1) Fan.A35 Fan.A36 Fan.A37 Fan.A38 Fan.A39
  else if i=6 then chunk a p P i Fan.A41 Fan.A42 Fan.A43 Fan.A44 Fan.A45 ++
    chunk a p P (i+1) Fan.A46 Fan.A47 Fan.A48 Fan.A49 Fan.A50
  else if i=8 then chunk a p P i Fan.A52 Fan.A53 Fan.A54 Fan.A55 Fan.A56 ++
    chunk a p P (i+1) Fan.A57 Fan.A58 Fan.A59 Fan.A60 Fan.A61
  else chunk a p P i Fan.A63 Fan.A64 Fan.A65 Fan.A66 Fan.A67 ++
    chunk a p P (i+1) Fan.A68 Fan.A69 Fan.A70 Fan.A71 Fan.A72

def rest (a p i : Nat) (P : Pos) : Nat → Script
  | 0 => [⟨.fork (Fan.forkAt i),false⟩]
  | k+1 => ⟨.fork (Fan.forkAt i),true⟩ :: (game a p i P ++ rest a p (i+2) P k)

def whole (a p : Nat) (P : Pos) (k : Nat) :=
  headers a P ++ (early a p P ++ rest a p 4 P k)

theorem regular (s : Size a p n g) (h : Whole a p n g P) (b : i+2≤p) :
    Probe a p P i (i+2) (game a p i P) (Fan.block a p i) := by
  unfold game Fan.block
  repeat' first | split |
    exact (copy s h _ _ _ _ _ i (by omega)).more (copy s h _ _ _ _ _ (i+1) (by omega))

theorem endMatch (s : Size a p n g) (h : Whole a p n g P) (b : i+2*k=p) :
    Last a p P i (rest a p i P k) (Fan.rest a p i k) := by
  induction k generalizing i with
  | zero =>
    have e : i=p := by omega
    subst i
    have y := fork a p p (Fan.forkAt p) P false
    refine ⟨y.keep,y.size,y.ring,?_⟩
    intro j v z
    change hop _ _ (roll [⟨.fork (Fan.forkAt p),false⟩] _ _ _)=
      run (feed (preview a p P j)) ([⟨Fan.forkAt p,branch,0⟩]++[⟨Fan.A73,Fan.tagO,p⟩]) z
    rw [runAppend,y.read j v,run,run]
    have y0 : feed (preview a p P j) ⟨Fan.A73,Fan.tagO,p⟩=O a p P := frontO s P v
    rw [run,run,y0];rfl
  | succ k ih =>
    exact (fork _ _ i (Fan.forkAt i) P true).last
      ((regular s h (i:=i) (by omega)).last (ih (i:=i+2) (by omega)))

theorem wholeFacts (s : Size a p n g) (h : Whole a p n g P) (b : 4+2*k=p) :
    Lens.fixed (whole a p P k) ∧ Lens.length (whole a p P k)=p ∧
    Lens.sound (whole a p P k) 0=Bell.state a p P ∧
    ∀ j, j<p → ∀ z, hop Fan.A73 (O a p P) (roll (whole a p P k) 0 j z)=
      run (feed (preview a p P j)) (Fan.word a p k) z := by
  let body := Fan.col a p 0 Fan.A9 Fan.A10 Fan.A11 Fan.A12 Fan.A13 ++
     Fan.col a p 1 Fan.A14 Fan.A15 Fan.A16 Fan.A17 Fan.A18 ++
     Fan.col a p 2 Fan.A19 Fan.A20 Fan.A21 Fan.A22 Fan.A23 ++
     Fan.col a p 3 Fan.A24 Fan.A25 Fan.A26 Fan.A27 Fan.A28
  have start : Probe a p P 0 4 (early a p P) body :=
    (((copy s h _ _ _ _ _ 0 (by omega)).more (copy s h _ _ _ _ _ 1 (by omega))).more
      (copy s h _ _ _ _ _ 2 (by omega))).more (copy s h _ _ _ _ _ 3 (by omega))
  have finish := start.last (endMatch s h b)
  obtain ⟨r,m,q,j⟩ := heads s P
  unfold whole
  refine ⟨fixedApp r finish.keep,by rw [appendLen,m,finish.size],by rw [appendSound,q,finish.ring],?_⟩
  intro i u z
  rw [appendRoll,m,j i u,finish.read i u]
  rw [show Fan.word a p k=prior a p ++ (body ++ Fan.rest a p 4 k) by rfl,runAppend (a:=prior a p)]
#print axioms wholeFacts
end
end Current.Wide.Bay

