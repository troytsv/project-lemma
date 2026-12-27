import EdgePassStrips
namespace EdgePass
open Interval Rim
noncomputable section
variable {a c x y : Nat} {P : Board}

variable {i j : Nat}

structure Index (a c i j : Nat) : Prop where
  lo : c+2<i
  mid : i≤j
  hi : j<a+3-2*c
  endH : j<2*c
  oddI : i%2=1
  oddJ : j%2=1

def Main (a c i j x y : Nat) :=
  Adj (c+3) i x y ∨ Adj (a+c+3) (a+i) x y ∨
  Adj (a+2+j-c) (a+c+1) x y ∨ Adj (2*a+2+j-c) (2*a+c+1) x y

def Loop (a c i j x y : Nat) := Main a c i j x y ∨ Adj (i+1) (a+3-2*c) x y

structure Odd (a c i j : Nat) (P : Board) : Prop extends Layer a c P where
  idx : Index a c i j
  miss : ¬P i
  jmax : ∀ y, Jay a c y → P y → y<a+i
  hmin : ∀ y, High a c y → P y → 2*a+1+j-c≤y
  j0 : P (a+c+2)
  h0 : P (2*a+1+j-c)
  keep : Kept P (Loop a c i j)

def Mode (a c i : Nat) (P : Board) := ∃ j, Odd a c i j P

theorem idxWindow (s : Size a c) (b : Index a c i j) (k : Loop a c i j x y) :
    y=x+1 ∧ (low a c x ∧ low a c y ∨
      (a+3≤x ∧ x<a+c+1) ∧ (a+3≤y ∧ y<a+c+1) ∨ a+c+1≤x) := by
  obtain ⟨_,_,_,_⟩ := s; obtain ⟨_,_,_,_,_,_⟩ := b
  unfold Loop Main Adj at k; unfold low
  omega

theorem afterFrame (s : Size a c) (u : Odd a c i j P) (k : Loop a c i j x y) (p : P x) :
    Layer a c (duo a c P x y) := by
  have := s.width; have := s.offset
  obtain ⟨e,b⟩ := idxWindow s u.idx k
  have q := survives (a:=a) (c:=c) (x:=x) ((u.keep _ _ k).mp p) (by omega) (by omega)
  apply u.toLayer.after
  rcases b with b|b|b
  · exact u.toFrame.two s (.inl b) p q
  · exact u.toFrame.two s (.inr b) p q
  exact (u.toFrame.stay s b).stay s (by omega)

set_option maxHeartbeats 1200000 in
theorem mainKept {v w : Nat} (s : Size a c) (b : Index a c i j)
    (k : Main a c i j x y) (h : Loop a c i j v w) :
    Gone a c x y v ↔ Gone a c x y w := by
  have e := (idxWindow s b (.inl k)).1
  rw [neighboring s e,neighboring s e]
  obtain ⟨_,_,_,_⟩ := s; obtain ⟨_,_,_,_,_,_⟩ := b
  unfold Loop Main Adj at h; unfold Main Adj at k
  rcases k with k|k|k|k <;> rcases h with (h|h|h|h)|h <;> omega

theorem mainReply (s : Size a c) (u : Odd a c i j P) (k : Main a c i j x y) (p : P x) :
    Odd a c i j (duo a c P x y) := by
  have e := (idxWindow s u.idx (.inl k)).1
  refine ⟨afterFrame s u (.inl k) p,u.idx,fun h => u.miss h.1.1,fun _ g h => u.jmax _ g h.1.1,
    fun _ g h => u.hmin _ g h.1.1,?_,?_,?_⟩
  · apply (duo_eq ..).mpr; refine ⟨u.j0,?_⟩
    rw [neighboring s e]
    obtain ⟨_,_,_,_,_,_⟩ := u.idx; obtain ⟨_,_,_,_⟩ := s; unfold Main Adj at k; omega
  · apply (duo_eq ..).mpr; refine ⟨u.h0,?_⟩
    rw [neighboring s e]
    obtain ⟨_,_,_,_,_,_⟩ := u.idx; obtain ⟨_,_,_,_⟩ := s; unfold Main Adj at k; omega
  intro v w h
  rw [duo_eq,duo_eq,u.keep _ _ h,mainKept s u.idx k h]

theorem mainPlay {v : Nat} (s : Size a c) (u : Odd a c i j P) (h : On (Main a c i j) v)
    (p : P v) : Return a c (Mode a c i) (cut a c P v) := by
  obtain ⟨x,y,k,e⟩ := h
  have f := (idxWindow s u.idx (.inl k)).1
  have := s.width; have := s.offset
  have g := u.keep x y (.inl k)
  rcases e with rfl|rfl
  · exact reply (g.mp p) (by unfold D; omega) ⟨j,mainReply s u k p⟩
  apply reply (g.mpr p) (by unfold D; omega); rw [swapped]
  exact ⟨j,mainReply s u k (g.mpr p)⟩
end
end EdgePass
