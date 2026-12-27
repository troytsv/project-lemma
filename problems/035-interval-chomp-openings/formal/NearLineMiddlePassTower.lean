import NearLineMiddlePassStar
namespace NearPass
open Interval NearRim
noncomputable section
variable {a c x : Nat} {P : Board}

structure Tower (a c : Nat) (P : Board) : Prop where
  field : closed a c P
  span : ∀ z, P z → z<a+(c-2) ∨ z=2*a-1 ∨ (2*a≤z ∧ z<2*a+(c-2))

def lowB (a c : Nat) (P : Board) := pop P a (a+(c-2))
def lowC (a c : Nat) (P : Board) := pop P (2*a) (2*a+(c-2))

def Quiet (a c : Nat) (P : Board) :=
  (¬P (2*a-1) ∧ ground a P%2=0 ∧ lowB a c P%2=0 ∧ lowC a c P%2=0) ∨
  (P (2*a-1) ∧ P a ∧ lowB a c P%2=1 ∧ ground a P%2=bit P (2*a) ∧ lowC a c P%2=bit P (2*a))

def Exit (a c : Nat) (P : Board) := ∃ x, P x ∧ Quiet a c (cut a c P x)
def WideExit (a c : Nat) (P : Board) := P a ∨ lowB a c P%2=0

theorem Tower.down (b : Tower a c P) (x : Nat) : Tower a c (cut a c P x) :=
  ⟨b.field.cutAt (Nat.zero_le _),fun z t=>b.span z t.1⟩

theorem calcB (s : Size a c) (p : P x) (l : a≤x) (u : x<a+(c-2)) :
    lowB a c (cut a c P x)+1=lowB a c P := by
  have := s.width; have := s.offset
  exact dPop (a:=a) (by omega) l u p

theorem calcC (s : Size a c) (p : P x) (l : 2*a≤x) (u : x<2*a+(c-2)) :
    lowC a c (cut a c P x)+1=lowC a c P := by
  have := s.width; have := s.offset
  exact dPop (a:=a) (by omega) l u p

theorem clearAB (s : Size a c) (b : Tower a c P)
    (u : ¬P (2*a-1)) (l : ground a P%2=1) : Exit a c P := by
  have := s.width; have := s.offset
  by_cases k : P 0
  · refine ⟨0,k,.inl ⟨fun t=>u t.1,by have := ground_one (show 0<a by omega) k c;omega,?_,?_⟩⟩
      <;> (first | unfold lowB | unfold lowC) <;> rw [pop0 (by intro z i j t;apply t.2;unfold D;omega)]
  obtain ⟨x,_,r,p⟩ := popPoint (show pop P 0 a≠0 by unfold ground at l;omega)
  refine ⟨x,p,.inl ⟨fun t=>u t.1,by have := ground_one r p c;omega,?_,?_⟩⟩
  all_goals
    first | unfold lowB | unfold lowC
    rw [pop0 (by
      intro z i j t
      exact k (b.field.2.2 z t.1 _ (.inl (by omega)) (by unfold D;omega)))]

theorem flatExit (s : Size a c) (b : Tower a c P)
    (u : ¬P (2*a-1)) (t : ¬Quiet a c P) : Exit a c P := by
  have := s.width; have := s.offset
  by_cases l : ground a P%2=0
  · by_cases f : lowB a c P%2=0
    · have v : lowC a c P%2≠0 := fun w=>t (.inl ⟨u,l,f,w⟩)
      obtain ⟨x,i,j,p⟩ := popPoint (show pop P (2*a) (2*a+(c-2))≠0 by unfold lowC at v;omega)
      have := calcC s p i j
      have k : lowB a c (cut a c P x)=lowB a c P := cPop (by omega) (by omega)
      exact ⟨x,p,.inl ⟨fun h=>u h.1,by rw [ground_zero (by omega)];exact l,by omega,by omega⟩⟩
    by_cases k : P a
    · have := calcB s k (Nat.le_refl _) (by omega)
      refine ⟨a,k,.inl ⟨fun h=>u h.1,by rw [ground_zero (by omega)];exact l,by omega,?_⟩⟩
      unfold lowC;rw [pop0 (by intro z i j q;apply q.2;unfold D;omega)]
    obtain ⟨x,i,j,p⟩ := popPoint (show pop P a (a+(c-2))≠0 by unfold lowB at f;omega)
    have := calcB s p i j
    refine ⟨x,p,.inl ⟨fun h=>u h.1,by rw [ground_zero i];exact l,by omega,?_⟩⟩
    unfold lowC
    rw [pop0 (by intro z i j q;exact k (b.field.2.2 z q.1 _ (.inr (by omega)) (by unfold D;omega)))]
  exact clearAB s b u (by omega)

end
end NearPass
