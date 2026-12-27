import CrestPassFifthMate
import CrestPassFifthCorner
import EdgeFifthGuard
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000

open Current.Wide.Arch.CrestPass

structure Solo (a c k m i : Nat) (P : Board) : Prop where
  f : Room a c (3*a) P
  slot : i=2 ∨ i=3 ∨ i=m+1
  q : ∀ t, t<a → (P (3*a+t) ↔ t≠i)
  tail : ∀ t, P (4*a+t) → t<a ∧ ((i=m+1 ∧ 2≤t ∧ t≤m) ∨ (i≤3 ∧ k+i<t))
  even : pop P (4*a) (5*a)%2=0

theorem Solo.low (s : Size a c k m) (e : m%2=0) (l : 10≤m) (w : 3*m≤k+1)
    (h : Solo a c k m i P) (u : x≤3*a) : ¬goodAt a c off P x := by
  have :=s.sum; have :=s.offset; have :=h.slot
  by_cases m' : i=m+1
  · refine CoastPass.initial s e (b:=3*a+m) ⟨h.f.toReady,?_⟩ (by omega) u
    intro t d g
    by_cases r : t<3*a
    · exact h.f.haveAt t d r
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤t)
    exact (h.q _ (by omega)).mpr (by omega)
  refine EdgeFifth.guard s e l w h.f (i:=i) (j:=a) (by omega) (by omega) (by omega) ?_ x u
  intro z p;rw [h.q z p,h.q _ (by omega)];omega

def route (k m i x : Nat) :=
  if i=m+1 then if x=2 then 1 else 2
  else if i=3 ∧ x=1 then k+4
  else if x=m+1 then 5-i else m+1

theorem Solo.reply (s : Size a c k m) (e : m%2=0) (l : 10≤m) (w : 3*m≤k+1)
    (h : Solo a c k m i P) (u : 1≤x) (v : x<a) (p : P (3*a+x)) :
    Answer a c P (3*a+x) (3*a+route k m i x) := by
  have :=s.sum; have :=s.offset; have :=h.slot;have :=(h.q _ v).mp p
  generalize t : route k m i x=y
  unfold route at t
  have d : 1≤y ∧ y<a ∧ x≠y ∧ y≠i := by repeat' first | omega | split at t
  let R:=duo a c P (3*a+x) (3*a+y)
  have f : Room a c (3*a) R := kept s h.f (by omega) (by omega)
  have q (j) (u : j<a) : R (3*a+j) ↔ j≠i ∧ j≠x ∧ j≠y := by
    unfold R;rw [duo_eq,h.q _ u];unfold Gone D;omega
  have cap (z) (a' : R z) : z<4*a := by
    apply Nat.lt_of_not_ge; intro b
    obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le b
    have := h.tail _ a'.1.1
    have d₁:=a'.1.2;have d₂:=a'.2
    unfold D at d₁ d₂
    repeat' first | omega | split at t
  refine ⟨p,⟨(h.q _ d.2.1).mpr d.2.2.2,by unfold D;omega⟩,?_⟩
  change Loss a c off R
  by_cases b : i=3 ∧ x=1
  · refine Trio.cornerLoss s e (by omega) l f cap ?_
    intro j u; rw [q j u];repeat' first | omega | split at t
  obtain ⟨r,j,g⟩ : ∃ r j, 1≤j ∧ j<a ∧ j≠m+1 ∧ (r=2 ∨ r=3 ∧ j≠1) ∧ j≠r ∧
      ∀ z, (z≠i ∧ z≠x ∧ z≠y ↔ z≠r ∧ z≠m+1 ∧ z≠j) := by
    by_cases z : i=m+1
    · by_cases g : x=2
      · refine ⟨2,1,?_⟩;rw [ite_eq_left z,ite_eq_left g] at t;refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩;intro;omega
      refine ⟨2,x,?_⟩;rw [ite_eq_left z,ite_eq_right g] at t;refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩;intro;omega
    rw [ite_eq_right z,ite_eq_right b] at t
    by_cases g : x=m+1
    · rw [ite_eq_left g] at t;refine ⟨2,3,by omega,by omega,by omega,by omega,by omega,?_⟩;intro;omega
    rw [ite_eq_right g] at t;refine ⟨i,x,by omega,by omega,by omega,by omega,by omega,?_⟩;intro;omega
  exact Trio.close s e (by omega) f cap g.1 g.2.1 g.2.2.1 g.2.2.2.1 g.2.2.2.2.1
    (fun z l=>(q z l).trans (g.2.2.2.2.2 z))

theorem Solo.loss (s : Size a c k m) (e : m%2=0) (l : 10≤m) (w : 3*m≤k+1)
    (h : Solo a c k m i P) : Loss a c off P := by
  have :=s.sum;have :=s.offset
  induction n : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind v ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,d⟩
    by_cases b : x≤3*a
    · exact h.low s e l w b ⟨p,d⟩
    by_cases t : x<4*a
    · obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
      exact (h.reply s e l w (by omega) (by omega) p).reject ⟨p,d⟩
    have r : x<5*a := by
      obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 4*a≤x)
      have :=h.tail j p;omega
    obtain ⟨y,v,j,q,k'⟩:=popOther (by omega : 4*a≤x) r p h.even
    have dec := size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
      (fun p=>p.1.2 (.inl rfl)) (5*a) r
    refine (Interval.recursion.mp d).2 ⟨y,⟨q,by unfold D;omega⟩,ih _ (n ▸ dec) (P:=duo a c P x y) ?_ rfl⟩
    refine ⟨kept s h.f (by omega) (by omega),h.slot,?_,fun t p=>h.tail t p.1.1,?_⟩
    · intro z u;rw [duo_eq,h.q _ u];unfold Gone D;omega
    have :=h.even
    have :=dropTwo (a:=a) (c:=c) (l:=4*a) p q k'.symm (by omega) r v j (by omega) (by omega)
    omega

#print axioms Solo.loss
#print axioms Solo.reply
#print axioms Solo.low

end
end Screen.DuoPass.FifthHigh
