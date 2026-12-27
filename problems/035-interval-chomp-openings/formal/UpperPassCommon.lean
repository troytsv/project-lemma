import UpperPassEarly
namespace UpperPass
open Interval Rim Rim.Fans
noncomputable section
variable {a c k m x y z i j l r e t u v : Nat} {P Q : Board}

theorem zeroB (f : Pass a c) (s : Base a c k m P) (w : P (2*a-1)) :
    Win a c (cut a c P a) := by
  have := s.s.arith
  apply Play.pick (x:=c-2) ⟨s.allA _ (by omega),by unfold D; omega⟩
  change Lose a c (duo a c P a (c-2))
  rw [swapped]
  refine f.five (twoLegal s.legal ..) ⟨⟨s.tail,by unfold D; omega⟩,by unfold D; omega⟩
    (absentA s _ (by omega)) ?_
  intro t lt; rw [duo_eq]; unfold Gone D
  constructor
  · omega
  intro h
  refine ⟨?_,by omega⟩
  rcases h with u|rfl
  · have := s.allB (t-a) (by omega)
    rwa [Nat.add_sub_of_le lt] at this
  exact w

theorem lastHigh (f : Pass a c) (s : Base a c k m P) (w : P (2*a-1))
    (h : High a c P) (l : 1≤i) (r : i<c-2) :
    Win a c (cut a c P (2*a+1-c+i)) := by
  have := s.s.arith
  apply Play.pick (x:=1) ⟨s.allA _ (by omega),by unfold D; omega⟩
  change Lose a c (duo a c P (2*a+1-c+i) 1)
  rw [swapped]
  refine f.six (twoLegal s.legal ..) ⟨⟨s.tail,?_⟩,?_⟩ ⟨⟨s.allB 0 (by omega),?_⟩,?_⟩
    ⟨⟨s.allC 0 (by omega),?_⟩,?_⟩ ⟨⟨w,?_⟩,?_⟩ (absentA s _ (by omega)) ?_ ?_
  all_goals try unfold D; omega
  · intro t p; have h := ((duo_eq ..).mp p).2; unfold Gone D at h; omega
  unfold Fans.far
  have drop := popDrop (Q:=duo a c P 1 (2*a+1-c+i)) (P:=fun _ => True)
    (show 2*a+1-c+1≤2*a+1-c+i by omega) (show 2*a+1-c+i<2*a-1 by omega) trivial (by
      intro t u v
      have z := h (t-(2*a+1-c)) (by omega) (by omega)
      unfold H at z
      rw [Nat.add_sub_of_le (by omega)] at z
      rw [duo_eq,and_iff_right z,true_and]; unfold Gone D; omega)
  rw [popfull (fun _ _ _ => trivial)] at drop
  omega

def Bcount (a : Nat) (P : Board) := pop P a (2*a-1)
def Whole (a c : Nat) (P : Board) := ∀ i, i<c-1 → P (a+i)

theorem highEq (s : Frame a c k m) (h : ∀ i, 1≤i → i<c-2 → (H a c P i ↔ H a c Q i))
    (p : highPairs c (H a c P)) : highPairs c (H a c Q) := by
  have := s.arith
  rcases p with g|⟨g,z⟩|⟨r,z,l,u,v,t,p,q,b,g⟩
  · exact .inl (fun i l r e => by rw [←h i (by omega) r,←h _ (by omega) (by omega),g i l r e])
  · refine .inr (.inl ⟨?_,mt (h _ (by omega) (by omega)).mpr z⟩)
    intro i l r e
    rw [←h i l (by omega),←h _ (by omega) (by omega),g i l r e]
  refine .inr (.inr ⟨r,z,l,u,v,t,(h _ (by omega) (by omega)).mp p,(h _ (by omega) v).mp q,
    fun i d e => mt (h i (by omega) e).mpr (b i d e),?_⟩)
  intro i l r e
  dsimp only
  rw [←h i (by omega) r,←h _ (by omega) (by omega)]
  exact g i l r e

theorem toFour (f : Pass a c) (s : Base a c k m P) (w : ¬P (2*a-1))
    (b : Whole a c P) (l : m≤i) (r : i<a-1) (q : P (a+i))
    (roof : i≤k+4 ∨ ∀ t, P t → t<2*a+k+4 ∨ 3*a≤t) (even : Bcount a P%2=0)
    (pair : highPairs c (H a c (cut a c P (a+i)))) :
    Lose a c (duo a c P a (a+i)) := by
  have := s.s.arith
  have p := s.allB 0 (by omega)
  refine f.four (twoLegal s.legal ..) ⟨⟨s.tail,?_⟩,?_⟩ ?_ (fun h => h.1.2 (.inl rfl)) ?_ ?_ ?_
    (highEq s.s ?_ pair)
  all_goals try unfold D; omega
  · intro t u; exact ⟨⟨s.allA t u,by unfold D; omega⟩,by unfold D; omega⟩
  · intro t h; have h' := ((duo_eq ..).mp h).2; unfold Gone D at h'
    have n : t≠2*a-1 := fun e => w (e ▸ h.1.1)
    rcases roof with h'|u
    · omega
    have := u _ h.1.1; omega
  · have := dPop (c:=c) (show 2*a-1≤a+a by omega) (Nat.le_refl a) (show a<2*a-1 by omega) p
    have e := dPop (a:=a) (c:=c) (x:=a+i) (show 2*a-1≤a+i+a by omega) (show a≤a+i by omega)
      (show a+i<2*a-1 by omega) (survives (a:=a) (x:=a) (c:=c) q (by omega) (by omega))
    unfold Bcount at even
    unfold duo; omega
  · intro j u v o
    rw [duo_eq,duo_eq,and_iff_right (b _ (by omega)),Nat.add_assoc a j 1,and_iff_right (b _ (by omega))]
    unfold Gone D; omega
  intro j u v; unfold H
  exact ⟨fun h => ⟨⟨h.1,by unfold D; omega⟩,h.2⟩,fun h => ⟨h.1.1,h.2⟩⟩

end
end UpperPass
