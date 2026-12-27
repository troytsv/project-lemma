import DuoPassLeafA
namespace Screen.DuoPass.Film
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m d l n i j x y t b r z u v : Nat} {P Q W : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 2400000
open Screen.Coast Layers

open Middle

open FifthHigh Narrow

open Dawn

def LeafGuard (a c k m : Nat) := ∀ {P : Board} {j:Nat}, Desk a c 1 P →
  (∀ t,3≤t→t≤4→¬P (4*a+t)) → ¬P (4*a+k+3) → ¬P (5*a-1) →
  (P (4*a+k+4) ∨ P (4*a+k+5)) → pop P (4*a+k+3) (5*a)%2=1 →
  4≤j → j<m → j%2=0 → pop P (4*a+k+3) (4*a+k+j)%2=0 → ¬goodAt a c off P (3*a+(k+j))

theorem leafOf (s : Bounds a c k m) (d : LeafGuard a c k m) (h : Desk a c 1 P)
    (x : ∀ t,3≤t→t≤4→¬P (4*a+t)) (y3 : ¬P (4*a+k+3)) (ym : ¬P (5*a-1))
    (y : P (4*a+k+4) ∨ P (4*a+k+5)) (e : pop P (4*a+k+3) (5*a)%2=1) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have cross {z t:Nat} (p:P z) (q:P t) (l:4*a+3≤z) (u:z<4*a+k+3) (v:4*a+k+3≤t) :
      Answer a c P z t := by
    have :=h.stop _ q
    refine ⟨p,⟨q,by unfold D;omega⟩,oneLoss s.toSize s.e s.l s.w (FifthHigh.one s (leaves s))
      (h.pair s.toSize p q l (by omega) (by omega)) (.inr ?_)⟩
    have b:=popDrop (Q:=duo a c P z t) v (by omega:t<5*a) q (by
      intro b l u;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega)
    omega
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨z,p,r⟩
  by_cases b:z≤3*a
  · exact CoastPass.initial s.toSize s.e h.f (by omega) b ⟨p,r⟩
  by_cases l:4*a≤z
  · by_cases u:z<4*a+3
    · have t:=(h.small (z-4*a) (by omega)).mp ((show z=4*a+(z-4*a) by omega) ▸ p)
      have :z=4*a+1:=by omega
      subst z;exact leafTip s h x y3 y e ⟨p,r⟩
    by_cases w:z<4*a+k+3
    · obtain ⟨t,b,j,q⟩:=popPoint (show pop P (4*a+k+3) (5*a) ≠ 0 by omega)
      exact (cross p q (by omega) w b).reject ⟨p,r⟩
    have b:=h.even
    rw [Rim.popAdd P (j:=4*a+k+3) (by omega) (by omega)] at b
    obtain ⟨t,b,j,q⟩:=popPoint (show pop P (4*a+3) (4*a+k+3) ≠ 0 by omega)
    exact ((cross q p b j (by omega)).flip (by unfold D;omega)).reject ⟨p,r⟩
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:3*a≤z)
  by_cases b:j≤k
  · exact leafEarly s h ym e (by omega) b ⟨p,r⟩
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega:k≤j)
  by_cases a₀:headCount a k j P%2=1
  · exact (Dawn.oddH s (evenTop s) h (by omega) (by omega) a₀).reject ⟨p,r⟩
  unfold headCount at a₀
  by_cases u:j=m
  · subst j
    rw [show 5*a=4*a+k+m+1 by omega,grow _ (by omega),
      bit0 (show ¬P (4*a+k+m) from by rw [show 4*a+k+m=5*a-1 by omega];exact ym),Nat.add_zero] at e
    omega
  by_cases d₀:4≤j ∧ j%2=0
  · exact d h x y3 ym y e (by omega) (by omega) (by omega) (by omega) ⟨p,r⟩
  have g :=Dawn.lane s h (by omega:2≤3) (by omega) (by omega:3<k+j) (by omega)
  have w:= (leaves s).odd g (by omega) (by omega) (by omega)
  apply (Interval.recursion.mp r).2
  refine ⟨3*a+3,⟨h.f.haveAt _ (by omega) (by omega),by unfold D;omega⟩,w ?_⟩
  rw [cutH s (by omega) (by omega)]
  by_cases b:j≤3
  · rw [pop0 (by intros;omega)]
  rw [Rim.popAdd P (j:=4*a+k+3+1) (by omega) (by omega),
    grow _ (by omega),bit0 y3,pop0 (by intros;omega)] at a₀
  omega
#print axioms leafOf
end
end Screen.DuoPass.Film
