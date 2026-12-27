import UpperPassBase
namespace UpperPass
open Interval Rim Rim.Fans
noncomputable section
variable {a c k m x y z i j l r e t u v : Nat} {P Q : Board}

def H (a c : Nat) (P : Board) := fun j => P (2*a+1-c+j)
def endsOdd (a c i : Nat) (P : Board) := ∃ j, Fans.last a c i P j ∧ j%2=1

theorem smallAT (f : Pass a c) (s : Base a c k m P) (lo : 0<i) (hi : i<a-c)
    (par : (Fans.low a i P%2=0 ∧ Fans.far a c i P%2=0) ∨
      (Fans.low a i P%2=1 ∧ Fans.far a c i P%2=1 ∧ endsOdd a c i P)) :
    Lose a c (duo a c P i (a-1)) := by
  have := s.s.arith
  have d : Fans.low a i (duo a c P i (a-1)) = Fans.low a i P := by
    apply popEq; intro t u v; rw [duo_eq]; exact and_iff_left (by unfold Gone D; omega)
  have g : Fans.far a c i (duo a c P i (a-1)) = Fans.far a c i P := by
    apply popEq; intro t u v; rw [duo_eq]; exact and_iff_left (by unfold Gone D; omega)
  have e := misses s.s (absentA (y:=a-1) s i (by omega)) hi
  apply (f.bare (twoLegal s.legal ..) (fun h => h.2 (.inl rfl)) hi ?_).mpr
  · unfold disjoint
    rw [d,g]
    rcases par with p|⟨b,r,j,⟨v,w,h,q⟩,y⟩
    · exact .inl ⟨e,p⟩
    refine .inr ⟨b,r,0,j,⟨lo,⟨⟨s.allB 0 (by omega),?_⟩,?_⟩,by omega⟩,
      ⟨v,w,⟨⟨h,?_⟩,?_⟩,fun t x y z => q t x y z.1.1⟩,by omega⟩ <;> unfold D <;> omega
  intro t h; have w := ((duo_eq ..).mp h).2; unfold Gone D at w; omega

theorem lowFull (b : ∀ j, j<i → P (a+j)) : Fans.low a i P = i := by
  unfold Fans.low
  rw [popfull (by
    intro t h k
    have := b (t-a) (by omega)
    rwa [Nat.add_sub_of_le h] at this)]
  omega

theorem topFull (b : ∀ j, j<i → P (2*a+j)) : Fans.top a i P = i := by
  unfold Fans.top
  rw [popfull (by
    intro t h k
    have := b (t-2*a) (by omega)
    rwa [Nat.add_sub_of_le h] at this)]
  omega

theorem farNil (s : Frame a c k m) (u : m-1≤i) : Fans.far a c i P = 0 := by
  have := s.arith; apply pop0; omega

theorem tailOut (f : Pass a c) (s : Base a c k m P) : Win a c (cut a c P (a-1)) := by
  have := s.s.arith
  apply Play.pick (x:=m-1) ⟨s.allA _ (by omega),by unfold D; omega⟩
  change Lose a c (duo a c P (a-1) (m-1))
  rw [swapped]
  apply smallAT f s (by omega) (by omega)
  left
  rw [lowFull (fun t h => s.allB t (by omega)),farNil s.s (by omega)]
  omega

theorem zeroC (f : Pass a c) (s : Base a c k m P) (u : 1≤i) (v : i≤m)
    (o : i%2=1) (w : i<m → ¬P (2*a-1)) (even : Fans.far a c i P%2=0) :
    Lose a c (duo a c P i (2*a)) := by
  have := s.s.arith
  have ms := absentA (y:=2*a) s i (by omega)
  have tt : duo a c P i (2*a) (a-1) := ⟨⟨s.tail,by unfold D; omega⟩,by unfold D; omega⟩
  have bb : duo a c P i (2*a) a := ⟨⟨s.allB 0 (by omega),by unfold D; omega⟩,by unfold D; omega⟩
  have lb : Fans.low a i (duo a c P i (2*a))%2=1 := by
    rw [lowFull (by intro t h; exact ⟨⟨s.allB t (by omega),by unfold D; omega⟩,by unfold D; omega⟩)]
    exact o
  have cc : Fans.top a i (duo a c P i (2*a))%2=0 := by
    have := popDrop (P:=P) (Q:=duo a c P i (2*a)) (Nat.le_refl (2*a)) (show 2*a<2*a+i by omega)
      (s.allC 0 (by omega)) (by intro t l r; rw [duo_eq]; apply and_congr_right; intro _; unfold Gone D; omega)
    have z : Fans.top a i P=i := topFull fun t h => s.allC t (by omega)
    unfold Fans.top at *; omega
  by_cases h : i=m
  · refine f.one (twoLegal s.legal ..) tt (by omega) ?_ bb (fun h => h.2 (.inl rfl))
      (misses s.s ms (by omega)) lb cc
    intro t h'; have z := ((duo_eq ..).mp h').2; unfold Gone D at z; omega
  refine f.extended (twoLegal s.legal ..) tt u (by omega) ms ?_ bb (fun h => h.2 (.inl rfl)) lb cc ?_
  · intro t h'
    have z := ((duo_eq ..).mp h').2; unfold Gone D at z
    have : t≠2*a-1 := fun e => w (by omega) (e ▸ h'.1.1)
    omega
  have eq : Fans.far a c i (duo a c P i (2*a)) = Fans.far a c i P := by
    apply popEq; intro t u v; rw [duo_eq]; exact and_iff_left (by unfold Gone D; omega)
  rwa [eq]

theorem oneC (f : Pass a c) (s : Base a c k m P) :
    Lose a c (duo a c P m (2*a+1)) := by
  have := s.s.arith
  have q := absentA (y:=2*a+1) s m (by omega)
  rw [show m=c-1 by omega] at q ⊢
  refine f.two (twoLegal s.legal ..) ⟨⟨s.tail,?_⟩,?_⟩ q ?_ ?_ ?_
  · unfold D; omega
  · unfold D; omega
  · intro t h; have w := ((duo_eq ..).mp h).2; unfold Gone D at w; omega
  · intro j h; exact ⟨⟨s.allB j (by omega),by unfold D; omega⟩,by unfold D; omega⟩
  intro j h; rw [duo_eq,and_iff_right (s.allC j (by omega))]; unfold Gone D; omega

end
end UpperPass
