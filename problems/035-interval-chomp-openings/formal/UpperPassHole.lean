import UpperPassStray
namespace UpperPass
open Interval Rim Rim.Fans
noncomputable section
variable {a c k m x y z i j l r e t u v : Nat} {P Q : Board}

def Range (k m e : Nat) := k+3≤e+m ∧ e≤k-2 ∧ e%2=0

theorem cutC (s : Frame a c k m) (g : Legal a c P)
    (n : ¬P (a+e)) (_v : e<a) (p : P x) :
    x<2*a+e ∨ (3*a+e≤x+m ∧ x<3*a+e) := by
  have := s.arith
  have h : ¬D a c (a+e) x := fun b => n (g.2.2 x p _ (.inr (by omega)) b)
  unfold D at h
  omega

theorem lowMissing (l : e<i) (b : ∀ j, j<i → (P (a+j) ↔ j≠e)) :
    Fans.low a i P + 1=i := by
  have h := popDrop (P:=fun _ => True) (Q:=P) (show a≤a+e by omega)
    (show a+e<a+i by omega) trivial (fun t u v => by
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le u
      rw [b j (by omega),true_and]
      omega)
  rw [popfull (fun _ _ _ => trivial)] at h
  unfold Fans.low; omega

structure Shield (a c k m e : Nat) (P : Board) : Prop extends Base a c k m P where
  zone : Range k m e
  pre : ∀ i, i≤k → (P (a+i) ↔ i≠e)
  wide : ∀ i, i<e → P (2*a+i)

theorem Shield.roof (p : Shield a c k m e P) (v : P x) :
    x<2*a+e ∨ 3*a+e≤x+m ∧ x<3*a+e := by
  have := p.s.arith
  obtain ⟨_,_,_⟩ := p.zone
  exact cutC p.s p.legal (fun b => ((p.pre e (by omega)).mp b) rfl) (by omega) v

theorem Shield.stops (p : Shield a c k m e P) (w : ¬P (2*a-1)) (v : P x) : x<2*a+e := by
  have := p.s.arith
  obtain ⟨_,_,_⟩ := p.zone
  have := cutC p.s p.legal (e:=a-1) (by rwa [show a+(a-1)=2*a-1 by omega]) (by omega) v
  have := p.roof v
  omega

theorem Shield.countC (p : Shield a c k m e P) (lo : m<i) (hi : i<a-c) :
    pop P (2*a+i-m) (2*a+i) = min i e + m - i := by
  have := p.s.arith
  obtain ⟨_,_,_⟩ := p.zone
  rw [popAdd _ (j:=2*a+min i e) (by omega) (by omega),pop0 (l:=2*a+min i e)
    (by intro x u v q; have := p.roof q; omega),popfull (by
      intro x u v
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤x by omega)
      exact p.wide j (by omega))]
  omega

theorem Shield.calm (p : Shield a c k m e P) : Calm a c m P := by
  intro i lo hi h
  have := p.s.arith
  obtain ⟨_,_,_⟩ := p.zone
  rw [p.countC lo hi]
  by_cases u : i≤e
  · omega
  by_cases v : i≤k+1
  · have := lowMissing (a:=a) (e:=e) (P:=P) (i:=i) (by omega) (fun j d => p.pre _ (by omega))
    omega
  omega

theorem Shield.earlyC (p : Shield a c k m e P) (f : Pass a c) (u : j<e) :
    Win a c (cut a c P (2*a+j)) := by
  have := p.s.arith
  obtain ⟨_,_,_⟩ := p.zone
  by_cases r : j+1<e
  · exact replyC f p.toBase (e:=e) (by omega) (by omega)
      (fun t l => (p.pre _ (by omega)).mpr (by omega)) p.wide u (.inr r)
  apply Play.pick (x:=e+2) ⟨p.allA _ (by omega),by unfold D; omega⟩
  change Lose a c (duo a c P (2*a+j) (e+2))
  rw [swapped]
  exact oneAC f p.toBase (by omega) (by omega)
    (by have := lowMissing (a:=a) (e:=e) (P:=P) (i:=e+2) (by omega) (fun j d => p.pre _ (by omega)); omega)
    (by rw [p.countC (by omega) (by omega)]; omega) (by omega) (by omega) (p.wide j u)

theorem Shield.earlyB (p : Shield a c k m e P) (f : Pass a c) (l : 0<j) (u : j≤k) (q : P (a+j)) :
    Win a c (cut a c P (a+j)) := by
  have := p.s.arith
  obtain ⟨_,_,_⟩ := p.zone
  have := (p.pre _ u).mp q
  let i := if j<e then (if j%2=1 then e else e+1) else j+1+j%2
  have b : m<i ∧ i≤k+1 ∧ j<i ∧ (i≤e ∧ i=e ∧ j<e ∧ j%2=1 ∨ i>e ∧ i%2=1 ∧ (j≥e ∨ j%2=0)) := by
    unfold i; repeat' first | split
    all_goals omega
  apply Play.pick (x:=i) ⟨p.allA _ (by omega),by unfold D; omega⟩
  change Lose a c (duo a c P (a+j) i)
  rw [swapped]
  refine oneAB f p.toBase (by omega) (by omega) ?_ ?_ l (by omega) q
  · by_cases v : i≤e
    · rw [lowFull (fun t h => (p.pre _ (by omega)).mpr (by omega))]
      omega
    have := lowMissing (a:=a) (e:=e) (P:=P) (i:=i) (by omega) (fun j d => p.pre _ (by omega))
    omega
  by_cases g : min j e + m<i
  · have : j<e := by omega
    rw [pop0 (by omega)]
  rw [popAdd _ (j:=2*a+min j e) (by omega) (by omega),pop0 (l:=2*a+min j e)
    (by intro x u v q; have := p.roof q; omega),popfull (by
      intro x u v
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤x by omega)
      exact p.wide j (by omega))]
  omega

end
end UpperPass
