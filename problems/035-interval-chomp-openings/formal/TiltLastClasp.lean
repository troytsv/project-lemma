import TiltLastCarry
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
namespace Tilt
open UpperShelf
open Screen.Coast
variable {a c k m n r i j l t u v x y z b : Nat} {P Q R : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 4200000



def clasp : List PairState := [
  ⟨0,448,1,0,false⟩,
  ⟨0,448,1,0,true⟩,
  ⟨0,449,1,1,false⟩,
  ⟨0,449,1,1,true⟩,
  ⟨0,450,0,0,true⟩,
  ⟨0,454,0,1,true⟩,
  ⟨0,932,0,1,false⟩,
  ⟨0,933,0,0,false⟩,
  ⟨130,438,0,0,true⟩,
  ⟨131,447,0,1,true⟩,
  ⟨131,447,1,0,true⟩,
  ⟨143,446,0,1,false⟩,
  ⟨143,446,1,0,false⟩,
  ⟨145,447,1,0,true⟩,
  ⟨146,438,0,0,true⟩,
  ⟨146,438,1,1,true⟩,
  ⟨147,444,0,0,true⟩,
  ⟨148,448,1,0,false⟩,
  ⟨148,448,1,0,true⟩,
  ⟨203,446,1,0,false⟩,
  ⟨204,445,0,0,false⟩,
  ⟨204,445,1,1,false⟩,
  ⟨460,447,1,0,true⟩,
  ⟨460,454,0,1,true⟩,
  ⟨473,446,0,1,false⟩,
  ⟨473,447,0,1,true⟩,
  ⟨473,448,1,0,false⟩,
  ⟨473,448,1,0,true⟩,
  ⟨476,438,1,1,true⟩,
  ⟨476,450,0,0,true⟩,
  ⟨488,438,0,0,true⟩,
  ⟨497,445,0,0,false⟩,
  ⟨513,438,0,0,true⟩,
  ⟨513,445,0,0,false⟩,
  ⟨513,449,1,1,false⟩,
  ⟨513,449,1,1,true⟩,
  ⟨516,447,1,0,true⟩,
  ⟨519,446,1,0,false⟩,
  ⟨543,445,1,1,false⟩,
  ⟨543,933,0,0,false⟩,
  ⟨544,446,1,0,false⟩,
  ⟨544,932,0,1,false⟩]

theorem claspStep : transitions clasp=true := by decide +kernel
theorem claspStop : terminal clasp=true := by decide +kernel

theorem claspStart {p q : Joint} (g : p ∈ glyphs) (h : q ∈ glyphs) (b : p.q=true) :
    (⟨123,125,0,0,true⟩ : PairState).next p q ∈ clasp := by
  have ok : (glyphs.all fun p=>glyphs.all fun q=>if p.q then
    decide ((⟨123,125,0,0,true⟩ : PairState).next p q ∈ clasp) else true)=true :=
      by decide +kernel
  have e := List.all_eq_true.mp (List.all_eq_true.mp ok _ g) _ h
  simpa only [b,↓reduceIte,decide_eq_true_eq] using e

theorem claspRead (n : Nat) (w : Bright a j P) (l : j≤3+2*n+2)
    (f : ∀ i, 1≤i → i≤3+2*n+2 → joint a k P i ∈ glyphs)
    (z : P (3*a+(3+2*n+2)))
    (b : lo a P (3+2*n+2)%2=0)
    (h : hi a k P (3+2*n+2)%2=0) :
    CrestRead.inside (joint a k P) Profile.right (n+1) 123=1 ∨
    CrestRead.inside (joint a k P) Profile.right (n+1) 125=1 := by
  have t :=claspStart (f _ (by omega : 1≤3+2*n+2) (by omega)) (f _ (by omega : 1≤3+2*n+1) (by omega))
      (onB.mpr z)
  rw [CrestRead.inside,CrestRead.inside]
  refine dualRun n claspStep claspStop w _ t (fun i l r=>f i l (by omega)) ?_ ?_ ?_
  · rw [show 3+2*n+2=3+2*n+1+1 by omega,loGrow a k,loGrow a k,
      show 3+2*n+1+1=3+2*n+2 by omega] at b
    simp only [PairState.next];omega
  · rw [show 3+2*n+2=3+2*n+1+1 by omega,hiGrow,hiGrow,
      show 3+2*n+1+1=3+2*n+2 by omega] at h
    simp only [PairState.next];omega
  intro g
  have :=w.even
  have e : j=3+2*n+1 := by omega
  have f' : (joint a k P (3+2*n+1)).q=true := onB.mpr (e ▸ w.mem)
  simp only [PairState.next,f',Bool.true_or]
#print axioms claspRead

end Tilt
end
end Screen.DuoPass.FifthHigh

