import NearLineMiddlePassLow
import NearLineMiddleHallTests
namespace NearPass.Band
open Interval NearRim
noncomputable section
variable {a c x y i j l r z : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


def pairs (P : Board) (l r : Nat) :=
  ∀ i, l≤i → i<r → i%2=l%2 → (P i ↔ P (i+1))

theorem pairs.mate (m : pairs P l r) (p : P x) (u : l≤x) (v : x<r) (e : r%2=l%2) :
    ∃ j, l≤j ∧ j+1<r ∧ j%2=l%2 ∧ P j ∧ P (j+1) ∧ (x=j ∨ x=j+1) := by
  by_cases t : x%2=l%2
  · exact ⟨_,u,by omega,t,p,(m _ u v t).mp p,.inl rfl⟩
  have j : l≤x-1 := by omega
  have k : P (x-1+1) := by rwa [Nat.sub_add_cancel (by omega)]
  exact ⟨_,j,by omega,by omega,(m _ j (by omega) (by omega)).mpr k,k,.inr (by omega)⟩

theorem pairs.sub (m : pairs P l r) (u : l≤i) (v : j≤r) (e : i%2=l%2) :
    pairs P i j := by
  intro z d w h
  exact m z (by omega) (by omega) (by omega)

theorem pairs.even (m : pairs P l r) (e : r%2=l%2) : pop P l r%2=0 := by
  induction r using Nat.strongRecOn with
  | ind r ih =>
    by_cases k : r≤l
    · rw [pop0 (by intro z i j;omega)]
    have v := m (r-2) (by omega) (by omega) (by omega)
    have t := ih (r-2) (by omega) (m.sub (Nat.le_refl l) (by omega) rfl) (by omega)
    have u : bit P (r-2)=bit P (r-2+1) := by unfold bit;rw [propext v]
    have d : pop P l (r-2+1+1) = pop P l r := by rw [show r-2+1+1=r by omega]
    rw [pop,pop,ite_eq_left (show l≤r-2 by omega),ite_eq_left (show l≤r-2+1 by omega)] at d
    omega

theorem pairs.byEq (m : pairs P l r) (e : r%2=l%2)
    (h : ∀ z, l≤z → z<r → (Q z ↔ P z)) : pairs Q l r := by
  intro i d u k
  rw [h _ d u,h _ (by omega) (by omega),m _ d u k]

theorem pairs.restrict (m : pairs P l r) (e : r%2=l%2)
    (h : ∀ z, l≤z → z<r → (Q z ↔ P z ∧ z<i)) (v : i%2=l%2) : pairs Q l r := by
  intro j d u k
  rw [h _ d u,h _ (by omega) (by omega),m _ d u k]
  exact and_congr_right (fun _=>by omega)

theorem pairs.drop (m : pairs P l r) (e : r%2=l%2)
    (h : ∀ z, l≤z → z<r → (Q z ↔ P z ∧ z≠i ∧ z≠i+1)) (v : i%2=l%2) : pairs Q l r := by
  intro j d u k
  rw [h _ d u,h _ (by omega) (by omega),m _ d u k]
  exact and_congr_right (fun _=>by omega)

theorem duoEq (a c x y z : Nat) (P : Board) :
    duo a c P x y z ↔ P z ∧ ¬D a c x z ∧ ¬D a c y z := and_assoc

theorem duoBefore (u : z<x+a) (v : z<y+a) :
    duo a c P x y z ↔ P z ∧ z≠x ∧ z≠y := by
  rw [duoEq];apply and_congr_right;intro _;unfold D;omega

theorem duoSame (u : z<x+a) (v : z<y+a) (e : z≠x) (f : z≠y) :
    duo a c P x y z ↔ P z := (duoBefore u v).trans (and_iff_left ⟨e,f⟩)

theorem duoCount (p : P x) (q : P y) (e : x≠y) (u : l≤x) (v : x<r)
    (d : l≤y) (w : y<r) (t : r≤l+a) (c : Nat) :
    pop (duo a c P x y) l r+2=pop P l r := by
  have h := dPop (a:=a) (c:=c) (by omega) u v p
  have k := dPop (a:=a) (c:=c) (by omega) d w (survives (a:=a) (c:=c) q e.symm (by omega))
  unfold duo;omega

theorem duoFrame (f : Frame a c P) (u : a≤x) (v : a≤y) :
    Frame a c (duo a c P x y) := (f.keep u).keep v

def pair (a c : Nat) (P : Board) (x y : Nat) :=
  goodAt a c off (cut a c P x) y ∧ goodAt a c off (cut a c P y) x

theorem both (p : P x) (q : P y) (e : x≠y) (l : y<x+a) (u : x<y+a)
    (w : Loss a c off (duo a c P x y)) : pair a c P x y := by
  have eq : duo a c P x y=duo a c P y x := by
    funext z;apply propext;rw [duoEq,duoEq];exact and_congr_right (fun _=>and_comm)
  exact ⟨⟨survives q e.symm l,w⟩,survives p e u,by rw [eq] at w;exact w⟩

end
end NearPass.Band
