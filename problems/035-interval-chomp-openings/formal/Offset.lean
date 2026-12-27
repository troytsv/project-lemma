import HalfCut
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
def fee (a r m w : Nat) (P : Board) := pop (T a P) w m < centers a m r P

structure Bright (a c r m w : Nat) (P : Board) : Prop extends Deck a c r m P where
  pivot : w<m
  parity : w%2=1
  leftB : intactTo a P w
  strike : pair a r P w
  back : transverse a r m P
  price : fee a r m w P

theorem Bright.z (s : Bright a c r m w P) : T a P 0 :=
  s.leftB _ (by have := s.parity; omega)

theorem Bright.small (σ : Pass a c) (s : Bright a c r m w P) (t : top a P 0)
    (h : ∀ i, top a P i → i<w) (l : w=1) : Loss a c σ.J P := by
  refine lone σ (w:=w) ⟨s.toDeck,fun i => ?_,s.z,s.pivot,s.strike,s.price,?_⟩
  · exact ⟨fun q => by have := h i q; omega,by rintro rfl; exact t⟩
  exact ⟨w,by omega,by omega,.inl rfl,by intro i d e; omega⟩

theorem Bright.one (σ : Pass a c) (s : Bright a c r m w P) (t : top a P 0)
    (p : T a P 1) (q : T a P 2) : failed a c σ.J P (a+1) := by
  have := s.length; have := s.size; have := s.pivot; have := s.parity; have := s.away
  let Q := duo a c P (a+1) (a+2)
  have u : 1<a := by omega
  have v : 2<a := by omega
  have y := (topMove (c:=c) (P:=P) u v).mpr ⟨q,by omega⟩
  apply reply y
  refine lone σ (w:=w) (m:=m) (r:=r) ⟨s.pairB u v p q (by omega),?_,
    (Tpair u v s.posA).mpr ⟨s.z,by omega,by omega⟩,s.pivot,?_,?_,?_⟩
  · intro i; refine ⟨fun g => ?_,?_⟩
    · have := cutB s.toCeiling u g.1; omega
    rintro rfl
    exact ⟨⟨t,by unfold D; omega⟩,by unfold D; omega⟩
  · obtain ⟨d,k⟩ := s.strike
    unfold pair left right at *
    rw [keepBoth (l:=r+w) (by omega) u v (by omega) (by omega)]
    refine ⟨?_,k⟩
    by_cases l : w=1
    · rw [keepBoth (by omega) u v (by omega) (by omega),d]
    have := loseBoth (l:=0) (u:=w) (c:=c) (by omega) p (by omega) (by omega) q
      (by omega) (by omega) (by omega)
    omega
  · have := s.price
    unfold fee centers at *
    rw [keepBoth (l:=m) (by omega) u v (by omega) (by omega)]
    have := popDiff (l:=w) (u:=m) (c:=c) (by omega) u v p q (by omega)
    omega
  refine ⟨min w 3,by omega,by omega,by omega,?_⟩
  intro i l k
  rw [Tpair u v (by omega),and_iff_right (s.leftB _ k)]
  omega

theorem Bright.gone (σ : Pass a c) (s : Bright a c r m w P) (t : ¬top a P 0)
    (h : right a r P 2%2=1) : failed a c σ.J P (a+1) := by
  have := s.length; have := s.size; have := s.away
  have u : 1<a := by omega
  have b := s.up (x:=a+1) (by omega)
  have e : endRow a (cut a c P (a+1)) := by
    intro i q; have := cutB s.toCeiling u q; obtain rfl : i=0 := by omega
    exact t q.1
  have d := (topMove (P:=P) (c:=c) u s.posA).mpr ⟨s.z,by omega⟩
  have l : left a (cut a c P (a+1)) 2=1 := by
    apply popSingle (by omega) (by omega) d
    intro j _ k f
    have := (topMove u (by omega)).mp f
    omega
  exact reply (b.floor 2 (by omega)) (σ.hit b e (by omega)
    ⟨by rw [l],by rw [right,keepPop (by omega) u (by omega)]; exact h⟩ d)

theorem Bright.middle (σ : Pass a c) (s : Bright a c r m w P)
    (p : T a P 1) (d : (top a P 0 ∧ T a P 2) ∨ (¬top a P 0 ∧ right a r P 2%2=1))
    (u : i<a) (q : T a P i) : failed a c σ.J P (a+i) := by
  have := s.away; have := s.size
  by_cases z : i=0
  · subst i; exact σ.zero s.toDeck q
  by_cases v : i=1
  · subst i; rcases d with ⟨t,g⟩|⟨t,g⟩
    · exact s.one σ t p g
    exact s.gone σ t g
  exact σ.oddReply s.toDeck (Nat.lt_of_le_of_lt (Nat.zero_le _) s.price) u q (by omega) s.z (by omega) (by omega) rfl p (by omega)
    (by intro j b k; omega)
end
end Layers
