import LastCutDrive
namespace EvenG.LastFront
open Interval Layers EvenH
noncomputable section
variable {a c m i j h t b r l u v w p x y z : Nat} {P Q : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4000

namespace LastCut

def loose (m r z : Nat) : Prop :=
  6*m+1≤z ∧ z<7*m+1 ∨ 9*m-4≤z ∧ z<9*m-2+r ∨ r=1 ∧ z=10*m-1

def pool (m r : Nat) (P : Board) : Board := fun z => P z ∧ loose m r z

structure Pair (a c m r p : Nat) (P : Board) : Prop where
  cur : Current a c (2*m) m P
  range : r≤2
  gap : 5*m+1≤p ∧ p%2=0 ∧ ((r=1 ∧ p=6*m) ∨ (r≠1 ∧ p≤6*m-2))
  fill : ∀ z,z<p → coast a (2*m) m z → P z
  edge : r=1 → ¬P (6*m)
  strip : ∀ z,7*m+1≤z → z<9*m-4 → P z
  tips : ∀ z,9*m-2+r≤z → z<p+a-r%2 → P z
  cap : ∀ z,P z → z<p+a
  row : ∀ q,q<4 → (pop P a (6*m-2+q)%2=1 ↔ q=r ∨ r≠1 ∧ q=2)
  even : pop (pool m r P) 0 (10*m)%2=0

namespace Pair

theorem frame (h : Pair a c m r p P) : Frame a c m P :=
  ⟨h.cur,fun z u => h.fill z (by have := h.gap; omega)⟩

theorem safeTest (h : Pair a c m r p P) (e : Edge a c m) : safe a m P := by
  have := e.eq; have := e.small; have := e.odd; have := h.range; have := h.gap
  intro q u d
  have := (h.row q u).mp d
  rw [slice (t:=p+a-r%2) (by omega)]
  · omega
  intro z l v
  exact ⟨fun g=>by have :=h.cap z g; omega,fun g=>h.tips z (by omega) g⟩

theorem upper (h : Pair a c m r p P) (e : Edge a c m) (pt : PTest a c m)
    (rt : RLaw a c m) (l : 6*m<x) (px : P x) (k : ¬loose m r x) :
    ∃ i, goodAt a c (wake a (2*m) m) (cut a c P x) i := by
  have := e.eq; have := e.small; have := h.range; have := h.gap; have := h.cap x px
  unfold loose at k
  by_cases b : x<9*m-4
  · exact h.frame.hit e pt h.strip (by omega) b
  have t:=(h.row r (by omega)).mpr (.inl rfl)
  exact h.frame.high e rt (by omega) (by omega) (by omega) px t
    (h.safeTest e r (by omega) t)

theorem lower (h : Pair a c m r p P) (e : Edge a c m) (rt : RLaw a c m)
    (l : a≤x) (u : x≤6*m) (px : P x) :
    (∃ i, goodAt a c (wake a (2*m) m) (cut a c P x) i) ∨
      r≠1 ∧ 5*m+1<x ∧ x<p ∧ x%2=1 := by
  have := e.eq; have := e.small; have := e.odd; have := h.range; have := h.gap
  have b : r=1 → x<6*m := by
    intro g
    have := h.edge g
    exact Nat.lt_of_le_of_ne u (fun k=>this (k ▸ px))
  by_cases v : (min x p+a-(9*m-2+3))%2=0
  · left
    apply h.frame.drive e rt (by omega) l (by omega) px _ (by omega) _ v
    · have :=h.row 3 (by omega); omega
    intro z lz uz
    exact ⟨fun g=>by have :=h.cap z g; omega,fun g=>h.tips z (by omega) (by omega)⟩
  by_cases w : r=1
  · left
    apply h.frame.drive e rt (r:=2) (t:=x+a) (by omega) l (by omega) px _ (by omega) _ (by omega)
    · have :=h.row 2 (by omega); omega
    intro z lz uz
    exact ⟨fun _=>uz,fun _=>h.tips z (by omega) (by omega)⟩
  right; omega

end Pair

end LastCut
end
end EvenG.LastFront
