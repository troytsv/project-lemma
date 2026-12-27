import Separate
import UpperPassCommon
namespace UpperPass
open Interval Rim Rim.Fans
noncomputable section
variable {a c k m x y z i j l r e t u v : Nat} {P Q : Board}

def neat (c : Nat) (U : Board) := aligned c U ∧ (U 2 → ¬U 3 → U 1)
def tilted (c : Nat) (U : Board) :=
  (∀ i, 1≤i → i<c-3 → i%2=1 → (U i ↔ U (i+1))) ∧ ¬U (c-3)
def stray (c : Nat) (U : Board) (r z : Nat) :=
  (∀ j, 1≤j → j≤3 → U j) ∧ 4≤r ∧ r<c-2 ∧ U r ∧
  aligned c (fun j => U j ∧ j≠r) ∧
  z<c-2 ∧ z%2=1 ∧ U z ∧ ∀ j, z<j → j<c-2 → ¬U j
def Cap (c : Nat) (U : Board) :=
  neat c U ∨ tilted c U ∨ ∃ r z, stray c U r z

variable {U V : Board}
theorem capEq (s : Frame a c k m) (h : ∀ i, 1≤i → i<c-2 → (V i ↔ U i)) (g : Cap c U) : Cap c V := by
  have := s.arith
  rcases g with ⟨t,u⟩|⟨t,u⟩|⟨r,z,t,l,p,q,o,b,v,e,f⟩
  · refine .inl ⟨?_,by rw [h 2 (by omega) (by omega),h 3 (by omega) (by omega),h 1 (by omega) (by omega)]; exact u⟩
    intro i d j y
    rw [h i (by omega) j,h _ (by omega) (by omega),t i d j y]
  · refine .inr (.inl ⟨?_,mt (h _ (by omega) (by omega)).mp u⟩)
    intro i d j y
    rw [h i d (by omega),h _ (by omega) (by omega),t i d j y]
  refine .inr (.inr ⟨r,z,fun j f g => (h j f (by omega)).mpr (t j f g),l,p,
    (h r (by omega) p).mpr q,?_,b,v,(h z (by omega) b).mpr e,
    fun j x y => mt (h j (by omega) y).mp (f j x y)⟩)
  intro i d j y
  dsimp only
  rw [h i (by omega) j,h _ (by omega) (by omega)]
  exact o i d j y

theorem readyAligned (s : Frame a c k m) (h : neat c (H a c P))
    (o : i%2=1) (u : i<c-2) (w : Fans.far a c i P%2=1) : endsOdd a c i P := by
  have := s.arith
  have ne : Fans.far a c i P≠0 := by omega
  unfold Fans.far at ne
  obtain ⟨v,d,t,p,q⟩ := Gap.popmax ne
  obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a+1-c≤v by omega)
  have bound : i≤j ∧ j<c-2 := by omega
  have y : ∀ t, j<t → t<c-2 → ¬H a c P t := fun t g k => q _ (by omega) (by omega)
  refine ⟨j,⟨bound.1,bound.2,p,y⟩,?_⟩
  by_cases ev : j%2=0
  · by_cases l : 4≤j
    · exact False.elim (y (j+1) (by omega) (by omega) ((h.1 j l bound.2 ev).mp p))
    obtain ⟨rfl,rfl⟩ : j=2 ∧ i=1 := by omega
    have p1 := h.2 p (y 3 (by omega) (by omega))
    unfold H at p1
    unfold Fans.far at w
    rw [popAdd _ (j:=2*a+1-c+2+1) (by omega) (by omega),
      pop0 (l:=2*a+1-c+2+1) (fun _ g t => q _ (by omega) t),
      popfull (fun z u v => by
        rcases (show z=2*a+1-c+1 ∨ z=2*a+1-c+2 by omega) with rfl|rfl <;> assumption)] at w
    omega
  omega

theorem capReady (s : Frame a c k m) (w : ¬P (2*a-1)) (h : Cap c (H a c P)) :
    Ready a c P := by
  have := s.arith
  refine ⟨fun t => False.elim (w t),?_⟩
  rcases h with h|⟨g,p⟩|⟨r,z,_,_,_,_,_,v,y,e,t⟩
  · exact fun _ => readyAligned s h
  · intro i o u h
    unfold Fans.far at h
    have e : 2*a-1=2*a+1-c+(c-3)+1 := by omega
    unfold H at p
    rw [e,pop,bit0 p] at h
    have j : pop P (2*a+1-c+i) (2*a+1-c+(c-3))%2=0 := by
      apply evenBlock (by omega)
      intro x y h
      unfold Adj at h
      obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a+1-c≤x by omega)
      rw [show y=2*a+1-c+(j+1) by omega]
      exact g j (by omega) (by omega) (by omega)
    split at h <;> omega
  intro i o u h
  refine ⟨z,⟨?_,v,e,t⟩,y⟩
  apply Nat.le_of_not_gt; intro l
  unfold Fans.far at h
  rw [pop0 (by
    intro x d b
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a+1-c≤x by omega)
    exact t j (by omega) (by omega))] at h
  omega

end
end UpperPass
