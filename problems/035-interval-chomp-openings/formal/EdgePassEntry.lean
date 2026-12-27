import EdgePassMode
namespace EdgePass
open Interval Rim
noncomputable section
variable {a c x y : Nat} {P : Board}

theorem firstFrame (s : Size a c) (k : low a c x) : Frame a c (cut a c (initial a c) x) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd
  obtain ⟨l,r⟩ := k
  refine ⟨(firstFloor s).after s (lowerFlag s (by omega) (by omega)),(full s).after s _,?_,?_,?_,?_,?_⟩
  · unfold N; rw [cPop (by omega) (by omega)]; exact firstN s
  · have g := dPop (a:=a) (c:=c) (P:=initial a c) (by omega) l r (.inl r)
    rw [popfull (P:=initial a c) (by intro y i j; exact .inl j)] at g
    unfold O; omega
  · rw [sameEdge s (by omega) (by unfold rim; omega)]
    unfold edge; rw [bit1 (show initial a c a from .inr (by omega)),
      bit1 (show initial a c (a+1) from .inr (by omega))]
  · unfold Z; rw [cPop (by omega) (by omega),popfull (by intro t i j; exact .inr (by omega))]; omega
  rw [sameToe s (by omega) (by omega)]; exact bit1 (.inr (by omega) : initial a c (a+2))

def Follow (a c x y : Nat) := x=c+1 ∧ y=2*a+2 ∨ c+2≤x ∧ y=a+c+1

theorem allowed (s : Size a c) (k : low a c x) (h : Follow a c x y) :
    cut a c (initial a c) x y := by
  have := s.width; have := s.offset
  unfold Follow at h; unfold low at k; unfold cut initial hole D; omega

theorem entry (s : Size a c) (k : low a c x) (h : Follow a c x y) (t : Nat) :
    duo a c (initial a c) x y t ↔
    (plain a c t ∧ t≠x) ∨ (a+c+2≤t ∧ t<a+x) ∨
    (2*a+3≤t ∧ 2*a+1+x-c≤t ∧ t<2*a+c+1) := by
  have := s.width; have := s.offset
  unfold Follow at h; unfold low at k; unfold duo cut initial hole plain D
  rcases h with ⟨_,_⟩|⟨_,_⟩ <;> omega

theorem layerEntry (s : Size a c) (k : low a c x) (h : Follow a c x y) :
    Layer a c (duo a c (initial a c) x y) := by
  have := s.width; have := s.offset
  have := k.1; have := k.2
  refine ⟨(firstFrame s k).stay s (by unfold Follow at h; omega),?_,?_⟩
  · intro t p; rw [entry s k h] at p
    unfold Jay High plain; unfold plain at p; omega
  intro t u i p j q
  rw [entry s k h] at p q
  unfold Jay at i; unfold High at j; unfold plain at p q
  omega

theorem interval {l r i j : Nat} (b : l≤r)
    (u : ∀ t, l≤t → t<r → (P t ↔ i≤t ∧ t<j)) :
    pop P l r=min r j-max l i := by
  by_cases c : max l i < min r j
  · rw [popAdd _ (show l≤max l i by omega) (show max l i≤r by omega),
      pop0 (by intro t f g h; have := (u t f (by omega)).mp h; omega),
      popAdd _ (show max l i≤min r j by omega) (show min r j≤r by omega),
      popfull (by intro t f g; exact (u t (by omega) (by omega)).mpr (by omega)),
      pop0 (by intro t f g h; have := (u t (by omega) g).mp h; omega)]
    omega
  rw [pop0 (by intro t f g h; have := (u t f g).mp h; omega)]
  omega

theorem evenEntry (s : Size a c) (k : low a c x) (h : Follow a c x y) (e : x=c+1 ∨ x%2=0) :
    Good a c (duo a c (initial a c) x y) := by
  have := s.width; have := s.offset; have := s.even; have := k.1; have := k.2
  apply six s ⟨layerEntry s k h,?_,?_⟩
  · unfold jCount
    rw [interval (i:=a+c+2) (j:=a+x) (by omega) (by
      intro t f g; rw [entry s k h]; unfold plain; omega)]
    omega
  unfold hCount
  rw [interval (i:=2*a+1+x-c) (j:=2*a+c+1) (by omega) (by
    intro t f g; rw [entry s k h]; unfold plain; omega)]
  omega

theorem oddEntry (s : Size a c) (k : low a c x) (h : Follow a c x y)
    (e : x≠c+1) (v : x%2=1) (r : x<2*c) :
    Good a c (duo a c (initial a c) x y) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have := k.1; have := k.2
  apply odd (i:=x) (j:=x) s ⟨layerEntry s k h,⟨by omega,by omega,by omega,r,v,v⟩,?_,?_,?_,?_,?_,?_⟩
  · intro p; exact p.1.2 (.inl rfl)
  · intro t j p; rw [entry s k h] at p; unfold Jay at j; unfold plain at p; omega
  · intro t j p; rw [entry s k h] at p; unfold High at j; unfold plain at p; omega
  · rw [entry s k h]; omega
  · rw [entry s k h]; omega
  intro t u m; rw [entry s k h,entry s k h]
  unfold Loop Main Adj at m; unfold plain
  rcases m with (m|m|m|m)|m <;> omega

end
end EdgePass
