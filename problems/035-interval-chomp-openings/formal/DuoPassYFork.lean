import DuoPassYPlain
namespace Screen.DuoPass.Y
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000


namespace Cycle

open Screen.Coast

structure Fork (a k m i : Nat) (P : Board) : Prop where
  lower : 4≤i
  upper : i≤m
  even : i%2=0
  band : ∀ z, i≤z → z≤k+i → P (3*a+z)
  low : ¬P (3*a+(i-1))
  high : ¬P (3*a+k+(i+1))
  lo : ∀ j, 3≤j → j<m → j%2=1 → j≠i-1 → (P (3*a+j) ↔ P (3*a+j+1))
  hi : ∀ j, 4≤j → j≤m → j%2=0 → j≠i → (P (3*a+k+j) ↔ P (3*a+k+j+1))

def flow (i j : Nat) := if i<j then 3 else if j=i-1 then 2 else 0

theorem collision (s : Bounds a c k m) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : ¬P (3*a+1)) (q2 : ¬P (3*a+2)) (t : ∀ z, P z → z≤4*a)
    (r : Fork a k m i P) : Loss a c off P := by
  have := s.w; have := s.l; have := s.e; have := s.sum; have := s.offset
  have := r.even; have := r.lower; have := r.upper
  have a' (z) (l : i≤z) (u : z≤m) : ink P (3*a+z)=true :=
    onB.mpr (r.band _ l (by omega))
  have b' (z) (l : 1≤z) (u : z≤i) : ink P (3*a+k+z)=true := by
    rw [Nat.add_assoc];exact onB.mpr (r.band _ (by omega) (by omega))
  have lo (z) (l : 3≤z) (u : z<m) (e : z%2=1) (g : z≠i-1) :
      ink P (3*a+(z+1))=ink P (3*a+z) := by
    rw [←Nat.add_assoc];unfold ink;rw [propext (r.lo _ l u e g)]
  have hi (z) (l : 2≤z) (u : z≤m) (e : z%2=0) (g : z≠i) :
      ink P (3*a+k+(z+1))=ink P (3*a+k+z) := by
    by_cases d : 4≤z
    · rw [←Nat.add_assoc];unfold ink;rw [propext (r.hi _ d u e g)]
    rw [b' _ (by omega) (by omega),b' _ (by omega) (by omega)]
  have l := offB.mpr r.low
  have h := offB.mpr r.high
  have mid : Covers a k m P := ⟨i,by omega,by omega,r.band⟩
  have g (z) (l : 3≤z) (u : z<m) :=
    inBand (P:=P) (b:=0) l u mid
      (fun _ _ _ => (and_iff_left (.inr rfl)).symm) (by omega) (by omega)
  refine decode s f q0 q1 q2 t (fun z l u=>onB.mp (b' z l (by omega))) 0
    (by omega) (pop0 (by intro z l u p; exact p (r.band _ (by omega) (by omega))))
    (flow i) ?_ ?_ (by unfold flow; split;omega;split;omega;rfl)
  · by_cases eq : i=m
    · subst i
      rw [show 4*a=3*a+k+(m+1) by omega,h,l]
      exact .inr (.inr ⟨rfl,by unfold flow;split;omega;split;omega;rfl,rfl,
        b' _ (by omega) (by omega),a' _ (by omega) (by omega),rfl,
        b' _ (by omega) (by omega),b' _ (by omega) (by omega)⟩)
    have t' : ink P (4*a)=ink P (3*a+k+m) := by
      rw [show 4*a=3*a+k+(m+1) by omega];exact hi _ (by omega) (by omega) s.e (by omega)
    by_cases x : i=m-2
    · rw [show m-1=i+1 by omega]
      exact .inr (.inl ⟨rfl,by unfold flow;split;omega;rw [ite_eq_left (by omega)],t',
        a' _ (by omega) (by omega),a' _ (by omega) (by omega),h,b' _ (by omega) (by omega)⟩)
    have v := g (m-1) (by omega) (by omega)
    have y := lo (m-1) (by omega) (by omega) (by omega) (by omega)
    have z := hi (m-2) (by omega) (by omega) (by omega) (by omega)
    rw [show m-1-1=m-2 by omega,show m-1+1=m by omega] at v
    rw [show m-1+1=m by omega] at y; rw [show m-2+1=m-1 by omega] at z
    exact .inl ⟨v,.inr ⟨rfl,by unfold flow;rw [ite_eq_left (by omega)],y,z,t'⟩⟩
  intro z n u o
  by_cases e : z=i+1
  · subst z
    exact .inr (.inl ⟨by unfold flow;rw [ite_eq_left (by omega)],
      by unfold flow;split;omega;rw [ite_eq_left (by omega)],a' _ (by omega) (by omega),
      a' _ (by omega) (by omega),h,b' _ (by omega) (by omega)⟩)
  by_cases d : z=i-1
  · subst z
    exact .inr (.inr ⟨by unfold flow;split;omega;rw [ite_eq_left (by omega)],
      by unfold flow;split;omega;split;omega;rfl,a' _ (by omega) (by omega),l,
      b' _ (by omega) (by omega),b' _ (by omega) (by omega)⟩)
  have y := lo z n (by omega) o d
  have w := hi (z-1) (by omega) (by omega) (by omega) (by omega)
  rw [show z-1+1=z by omega] at w
  refine .inl ⟨g _ n (by omega),?_⟩
  by_cases v : i<z
  · exact .inr ⟨by unfold flow;rw [ite_eq_left (by omega)],by unfold flow;rw [ite_eq_left (by omega)],y,w⟩
  left;rw [y,w];simp [cost,flow];repeat' (split <;> try omega)
#print axioms collision
end Cycle

end
end Screen.DuoPass.Y

