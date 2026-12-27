import ArchCapeTail
import ArchQuayLine
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Upper
open Profile CapeRead Relay
set_option maxHeartbeats 1800000
variable {f : Nat → Joint}

theorem runShort (m : Nat) (l : 2≤j) (b : j≤3+2*m) (e : j%2=0)
    (band : Band f j (3+2*m)) : inside f noQ m 348=1 := by
  induction m with
  | zero =>
    rw [inside,band.high 3 (by omega) (by omega),
      band.atPos 2 (by omega) (by omega),band.low 1 (by omega) (by omega)]
    decide +kernel
  | succ m ih =>
    rw [inside]
    by_cases g : j=3+2*m+1
    · rw [band.high (3+2*m+2) (by omega) (by omega),
        band.atPos (3+2*m+1) (by omega) (by omega),
        show stride behindH dropD 348=346 by decide +kernel]
      exact close346 m fun i x y=>band.low i x (by omega)
    rw [band.high (3+2*m+2) (by omega) (by omega),
        band.high (3+2*m+1) (by omega) (by omega),
        show stride behindH behindH 348=348 by decide +kernel]
    exact ih (by omega) (band.trim (by omega))

def blank : Joint := ⟨false,true,false,true⟩
theorem skipped (m : Nat) (l : 2≤j) (b : j<3+2*m+2) (e : j%2=0)
    (band : Band f j (3+2*m+2)) (x : f (3+2*m+4)=blank) (y : f (3+2*m+3)=blank) :
    inside f noQ m (header m f 3)=1 := by
  rw [header,x,y,band.high (3+2*m+2) (by omega) (by omega)]
  by_cases g : j=3+2*m+1
  · rw [band.atPos (3+2*m+1) (by omega) (by omega),
        show openAt blank blank behindH dropD 3=346 by decide +kernel]
    exact close346 m fun i d w=>band.low i d (by omega)
  rw [band.high (3+2*m+1) (by omega) (by omega),
      show openAt blank blank behindH behindH 3=348 by decide +kernel]
  exact runShort m l (by omega) e (band.trim (by omega))

theorem firstGap (m : Nat)
    (x : f (3+2*m+4)=behindH) (y : f (3+2*m+3)=dropD)
    (z : f 1=blank) (p : ∀ i, 2≤i → i≤3+2*m+2 → f i=first) :
    inside f right m (header m f 3)=1 := by
  rw [header,x,y,p (3+2*m+2) (by omega) (by omega),p (3+2*m+1) (by omega) (by omega),
      show openAt behindH dropD first first 3=414 by decide +kernel]
  exact constant (v:=first) (w:=blank) (by decide +kernel) (by decide +kernel)
    z fun i l h=>p i l (by omega)
#print axioms skipped
#print axioms firstGap
end Upper
end
end Current.Wide.Arch

