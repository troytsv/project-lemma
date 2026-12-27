import ArchLensFar
import ArchBankChain
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Tide
open Profile CapeRead Relay Cape Bank
set_option maxHeartbeats 1800000
variable {f : Nat → Joint} {g : Nat → Slot}
def gap : Joint := ⟨true,true,false,false⟩

theorem afterGap (m : Nat) (p : ∀ i, 1≤i → i≤3+2*m → f i=first) :
    inside f right m 113=1 :=
  constant (v:=first) (w:=first) (by decide +kernel) (by decide +kernel)
    (p 1 (by omega) (by omega)) (fun i l=>p i (by omega))

theorem beforeGap (m : Nat) (lo : 1≤j) (hi : j≤3+2*m)
    (x : f j=gap) (p : ∀ i, 1≤i → i≤3+2*m → i≠j → f i=first) :
    inside f right m 118=1 := by
  induction m with
  | zero =>
    rw [inside]
    rcases show j=3 ∨ j=2 ∨ j=1 by omega with rfl|rfl|rfl
    · rw [x,p 2 (by omega) (by omega) (by omega),p 1 (by omega) (by omega) (by omega)]
      decide +kernel
    · rw [p 3 (by omega) (by omega) (by omega),x,p 1 (by omega) (by omega) (by omega)]
      decide +kernel
    rw [p 3 (by omega) (by omega) (by omega),p 2 (by omega) (by omega) (by omega),x]
    decide +kernel
  | succ m ih =>
    rw [inside]
    by_cases u:j=3+2*m+2
    · subst j
      rw [x,p (3+2*m+1) (by omega) (by omega) (by omega),
        show stride gap first 118=113 by decide +kernel]
      exact afterGap m fun i l t=>p i l (by omega) (by omega)
    rw [p (3+2*m+2) (by omega) (by omega) (by omega)]
    by_cases d:j=3+2*m+1
    · subst j
      rw [x,show stride first gap 118=113 by decide +kernel]
      exact afterGap m fun i l t=>p i l (by omega) (by omega)
    rw [p (3+2*m+1) (by omega) (by omega) (by omega),show stride first first 118=118 by decide +kernel]
    exact ih (by omega) fun i l t=>p i l (by omega)

theorem oneGap (m : Nat) (lo : 1≤j) (hi : j≤3+2*m+2)
    (x : f j=gap) (y : f (3+2*m+4)=gap) (p : ∀ i, 1≤i → i≤3+2*m+3 → i≠j → f i=first) :
    inside f right m (header m f 9)=1 := by
  rw [header,y,p (3+2*m+3) (by omega) (by omega) (by omega)]
  by_cases u:j=3+2*m+2
  · subst j
    rw [x,p (3+2*m+1) (by omega) (by omega) (by omega),
      show openAt gap first gap first 9=113 by decide +kernel]
    exact afterGap m fun i l t=>p i l (by omega) (by omega)
  rw [p (3+2*m+2) (by omega) (by omega) (by omega)]
  by_cases d:j=3+2*m+1
  · subst j
    rw [x,show openAt gap first first gap 9=113 by decide +kernel]
    exact afterGap m fun i l t=>p i l (by omega) (by omega)
  rw [p (3+2*m+1) (by omega) (by omega) (by omega),show openAt gap first first first 9=118 by decide +kernel]
  exact beforeGap m lo (by omega) x fun i l t=>p i l (by omega)

theorem brightRun (r : Nat) (h : ∀ i, n<i → i≤n+(0+2*r) → g i=both) :
    outside n g r 17=17 := by
  induction r with
  | zero => rw [outside];decide +kernel
  | succ r ih =>
    rw [outside,h _ (by omega) (by omega),h _ (by omega) (by omega),
      show shrink both both 17=17 by decide +kernel]
    exact ih fun i l t=>h i l (by omega)

theorem gapRun (b : n+(0+2*r)=k) (d : n+4≤k) (p : g k=lit) (q : g (k-1)=dark)
    (h : ∀ i, n<i → i<k-1 → g i=both) : outside n g r 3=17 := by
  obtain ⟨z,rfl⟩:∃ z,r=z+1+1:=⟨r-2,by omega⟩
  rw [outside,show n+(0+2*(z+1)+2)=k by omega,show n+(0+2*(z+1)+1)=k-1 by omega,p,q,
    show shrink lit dark 3=8 by decide +kernel,outside,h (n+(0+2*z+2)) (by omega) (by omega),
    h (n+(0+2*z+1)) (by omega) (by omega),show shrink both both 8=17 by decide +kernel]
  exact brightRun z fun i l t=>h i l (by omega)

theorem twoGap (m : Nat) (x : f (3+2*m+3)=gap) (y : f (3+2*m+4)=gap)
    (p : ∀ i, 1≤i → i≤3+2*m+2 → f i=first) :
    inside f right m (header m f 17)=1 := by
  rw [header,y,x,p (3+2*m+2) (by omega) (by omega),p (3+2*m+1) (by omega) (by omega),
    show openAt gap gap first first 17=140 by decide +kernel]
  exact constant (v:=first) (w:=first) (by decide +kernel) (by decide +kernel)
    (p 1 (by omega) (by omega)) (fun i l h=>p i (by omega) (by omega))

theorem atEnd (m : Nat) (x : f (3+2*m+3)=behindH) (y : f (3+2*m+4)=lastN)
    (d : f (3+2*m+2)=dropD) (e : f 1=Profile.pair)
    (p : ∀ i, 2≤i → i≤3+2*m+1 → f i=first) :
    inside f right m (header m f 3)=1 := by
  rw [header,y,x,d,p (3+2*m+1) (by omega) (by omega),
    show openAt lastN behindH dropD first 3=280 by decide +kernel]
  exact constant (v:=first) (w:=Profile.pair) (by decide +kernel) (by decide +kernel)
    e (fun i l h=>p i l (by omega))
#print axioms oneGap
#print axioms twoGap
#print axioms gapRun
#print axioms atEnd
end Tide
end
end Current.Wide.Arch

