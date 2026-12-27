import DuoPassComplete
import CoastPassBelow
import Lock

namespace CheckCoast
open JournalSix Interval
variable {a c r m : Nat}

theorem tests (s:Layers.Params a c r m) (h:10≤m) (w:3*m≤r) :
    Screen.Tests a c r m :=
  Screen.Coast.tests s h w (Screen.DuoPass.ready s h w)

theorem shield (h:11≤c) (w:4*c≤a+4) (e:a%2=0) (o:c%2=1) :
    Silent a c (Physical.Board a c) (7*a+2*c-7) := by
  have s : Layers.Params a c (a-(c-1)) (c-1) :=
    ⟨⟨by omega,by omega,by omega,by omega⟩,by omega,by omega,by omega,by omega,by omega⟩
  have u:=Screen.shield s (by omega) (by omega) (tests s (by omega) (by omega))
  rw [show Screen.base a (c-1)+Layers.wall a (c-1)=7*a+2*c-7 by
    unfold Screen.base Layers.wall;omega] at u
  exact u

theorem blocked (h:11≤c) (w:4*c≤a+4) (e:a%2=0) (o:c%2=1) :
    ∀ x, ¬opening a c x :=
  doubleSilence (by unfold Region;omega) (by omega) (by omega) (shield h w e o)
    (Layers.consecutive _ _ (by omega) (by omega) e o)

theorem second (h:11≤c) (w:4*c≤a+4) (e:a%2=0) (o:c%2=1) :
    Wins a c .B (S a c) := by
  have r:Region a c:=by unfold Region;omega
  rw [represent r .empty,show Physical.positive (S a c)=Physical.Board a c by
    funext y;exact propext (and_congr_right fun _=>Physical.monoid (by omega))]
  exact recursion.mpr ⟨id,fun ⟨x,p⟩ => blocked h w e o x ((physicalOpen r).mpr p)⟩

theorem raw : ∀ a c : Nat, 11≤c → 4*c≤a+4 → a%2=0 → c%2=1 →
    Physical.Lost a c (fun x=>0<x ∧ ∃ L:List Nat,L.sum=x ∧ ∀ g∈L,a≤g ∧ g≤2*a-c) ∧
    ∀ x, 0<x → (∃ U:List Nat,U.sum=x ∧ ∀ v∈U,a≤v ∧ v≤2*a-c) →
    ¬ Physical.Lost a c (fun y=>(0<y ∧ Physical.Sum a c y) ∧
      (y<x ∨ ¬∃ T:List Nat,T.sum=y-x ∧ ∀ t∈T,a≤t ∧ t≤2*a-c)) := by
  intro a c h w e o
  have u: c<a := by omega
  constructor
  · have z:=(Physical.loses u S.empty).mp (second h w e o)
    rw [show Physical.positive (S a c)=Physical.Board a c by
      funext y;exact propext (and_congr_right fun _=>Physical.monoid u)] at z
    exact z
  exact fun x p q v=>blocked h w e o x ((Physical.equiv u).mpr ⟨⟨p,q⟩,v⟩)

#print axioms tests
#print axioms shield
#print axioms blocked
#print axioms second
#print axioms raw
end CheckCoast
