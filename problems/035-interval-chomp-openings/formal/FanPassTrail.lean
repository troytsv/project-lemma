import FanPassFive
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}
def trail (a c : Nat) (P : Board) := ∀ t, P t → t≤a ∨ 2*a+2-c≤t ∧ t≤2*a
theorem trail.high (s : Size a c) (h : trail a c P) :
    split a c 1 (cut a c P (a-1)) := by
  have := s.width;have := s.offset
  rintro y ⟨p,d⟩;have := h _ p;unfold D at d;omega

theorem trail.T (s : Size a c) (g : Legal a c P) (h : trail a c P)
    (j : P a) (e : ground a c P%2=0) :
    Lose a c (cut a c P (a-1)) ↔
      far a c 1 P%2=1 ∧ ∃ v, last a c 1 P v ∧ v%2=1 := by
  have := s.width;have := s.offset
  rw [bare s (step g _) (gone _ _ _ _) (by omega) (h.high s)]
  unfold disjoint low far
  rw [grSame (by omega),cPop (by omega) (by omega),cPop (by omega) (by omega)]
  have l : pop P a (a+1)=1 := popSingle (by omega) (by omega) j (by intros;omega)
  rw [l]
  have v : ∀ z, z<c-2 → (cut a c P (a-1) (2*a+1-c+z) ↔ P (2*a+1-c+z)) :=
    fun _ _ => ⟨fun f => f.1,fun f => survives f (by omega) (by omega)⟩
  have eq (y) : last a c 1 (cut a c P (a-1)) y ↔ last a c 1 P y := by
    unfold last
    exact and_congr_right fun _ => and_congr_right fun b => by
      rw [v _ b]
      exact and_congr_right fun _ => forall_congr' fun z => imp_congr_right fun _ =>
        imp_congr_right fun k => not_congr (v z k)
  constructor
  · rintro (m|⟨_,f,u,w,⟨b,_⟩,l,t⟩)
    · omega
    exact ⟨f,w,(eq w).mp l,by omega⟩
  rintro ⟨f,y,b,o⟩
  exact .inr ⟨rfl,f,0,y,⟨by omega,survives j (by omega) (by omega),by omega⟩,
    (eq y).mpr b,by omega⟩

theorem highAttack (s : Size a c) (g : Legal a c P) (h : trail a c P)
    (t : P (a-1)) (j : P a) (e : ground a c P%2=0)
    (u : P (a-c-1)) (v : P (a-c-2)) (q : P x) (lo : 0<x) (hi : x<a-c) :
    Win a c (cut a c P x) := by
  have := s.width;have := s.offset
  have aux : ∃ y, cut a c P x y ∧ 2<y ∧ y<a-c ∧ (x=a-c-1 ∨ y=a-c-1) := by
    by_cases l : x=a-c-1
    · exact ⟨a-c-2,survives v (by omega) (by omega),by omega,by omega,.inl l⟩
    exact ⟨a-c-1,survives u (by omega) (by omega),by omega,by omega,.inr rfl⟩
  obtain ⟨y,p,b,k,d⟩ := aux
  exact Play.pick p (singleton s (pair g _ _)
    (survives (survives t (by omega) (by omega)) (by omega) (by omega))
    (survives (survives j (by omega) (by omega)) (by omega) (by omega))
    (by rintro z ⟨⟨q,r⟩,l⟩;have := h _ q;unfold D at r l;omega)
    (by have := grTwo q hi p k;unfold duo at this;omega))

theorem farEnd (s : Size a c) (f : far a c i P%2=1) : ∃ v, last a c i P v := by
  have := s.width;have := s.offset
  unfold far at f
  obtain ⟨z,u,b,p,t⟩ := Gap.popmax (P:=P) (l:=2*a+1-c+i) (r:=2*a-1) (by omega)
  refine ⟨z-(2*a+1-c),by omega,by omega,?_,fun y _ _ => t _ (by omega) (by omega)⟩
  rwa [show 2*a+1-c+(z-(2*a+1-c))=z by omega]

theorem trail.shrink (s : Size a c) (g : Legal a c P) (h : trail a c P)
    (t : P (a-1)) (j : P a) (e : ground a c P%2=0) (f : far a c 1 P%2=0)
    (r : P x) (m : x=2*a ∨ x=2*a-1) (d : ∀ y, y=2*a ∨ y=2*a-1 → P y → y=x) :
    Win a c P := by
  have := s.width;have := s.offset
  refine Play.pick r (groundFar s (step g _) (survives t (by omega) (by omega))
    (survives j (by omega) (by omega)) (by rwa [grSame (by omega)]) ?_ ?_)
  · intro y q
    have := h _ q.1
    have ne : ¬(y=2*a ∨ y=2*a-1) := fun w => q.2 (.inl (d y w q.1).symm)
    unfold rim;omega
  unfold far;rw [cPop (by omega) (by omega)];exact f
end
end Rim.Fans
