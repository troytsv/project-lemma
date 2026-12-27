import MiddleSwitchBareTop
namespace Screen.Coast.Shear
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile
open Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j x y t m s b d : Nat} {P : Board} {f : Nat → Joint}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000


theorem evenLow (w : Rows f k n i j x y) 
    (kn : n+3≤k) (mn : 3+2*m+3=n)
    (jx : j<x) (xn : x≤n-2) (yn : y=n) (e : x%2=0) (r : (s,0) ∈ rim) :
    inside f ⟨true,true,true⟩ m (header m f s)=1 := by
  have :=w.ij; have :=w.li
  rw [header,starts r,
    w.pairAt (t:=3+2*m+3) (by omega) (by omega) (by omega) (by omega),
    w.solidAt (t:=3+2*m+2) (by omega) (by omega) (by omega) (by omega)]
  by_cases z : x=n-2
  · rw [w.behindHAt (t:=3+2*m+1) (by omega) (by omega) (by omega) (by omega)]
    apply plainTop m (w.center (b:=n) (by omega) (by omega) (by omega) (by omega)
      (by intro v l u; omega)) (by omega)
    rw [show tally n (3+2*m)=0 from ite_eq_right (by omega)]
    decide +kernel
  rw [w.solidAt (t:=3+2*m+1) (by omega) (by omega) (by omega) (by omega),
    show openAt Profile.pair solid solid 7=177 by decide +kernel]
  apply scanEven m (w.center (b:=x+1) (by omega) (by omega) (by omega) (by omega)
    (by intro v l u; omega)) jx e (by omega) (w.behindHAt (t:=x) (by omega) (by omega) (by omega) (by omega))
  intro v l u
  exact w.solidAt (t:=v) (by omega) (by omega) (by omega) (by omega)

theorem oddLow (w : Rows f k n i j x y) (lo : 4≤j)
    (kn : n+3≤k) (mn : 3+2*m+3=n)
    (jx : j<x) (xn : x<n-1) (yn : y=k+x+1) (e : x%2=1) (r : (s,0) ∈ rim) :
    inside f ⟨true,true,true⟩ m (header m f s)=1 := by
  have :=w.ij; have :=w.li
  rw [header,starts r,
    w.firstAt (t:=3+2*m+3) (by omega) (by omega) (by omega) (by omega),
    w.solidAt (t:=3+2*m+2) (by omega) (by omega) (by omega) (by omega)]
  have center := w.center (b:=x+1) (t:=x-1) (by omega) (by omega) (by omega) (by omega)
    (by intro v l u; omega)
  have blank := w.behindHAt (t:=x) (by omega) (by omega) (by omega) (by omega)
  by_cases z : x=n-3
  · rw [w.firstAt (t:=3+2*m+1) (by omega) (by omega) (by omega) (by omega),
      show openAt Profile.first solid Profile.first 7=178 by decide +kernel]
    exact crossOdd m center jx (by omega) blank (by omega)
  rw [w.solidAt (t:=3+2*m+1) (by omega) (by omega) (by omega) (by omega),
    show openAt Profile.first solid solid 7=179 by decide +kernel]
  apply scanOdd m center jx (by omega) e (by omega) blank (w.firstAt (t:=x+1) (by omega) (by omega) (by omega) (by omega))
  intro v l u
  exact w.solidAt (t:=v) (by omega) (by omega) (by omega) (by omega)

#print axioms evenLow
#print axioms oddLow
end
end Screen.Coast.Shear

