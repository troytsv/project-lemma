module

public import Proof.Joined

@[expose] public section

namespace Thin.Fold.Design
variable {r m a k j : Int} (D : Design r m a) (s : State)

theorem secondRails (h : D.onAt s 1 j) : 2≤j ∧ j≤m-2 := by
  have := D.sizes
  have := D.L.noTurn
  have := D.R.noTurn
  unfold onAt fixedTurn freeTurn band at h
  omega

theorem west : ∃ i, D.network s (i,0) (1,0) ∧ col r a (i,0)=0 := by
  have := D.sizes
  have := D.colour
  have := D.shade
  have := D.lp
  rcases D.L.freeSecond with e|e
  · obtain ⟨d,y⟩ := D.straight (s:=s) (k:=1) (i:=0)
      (fun v => by have := D.secondRails s v;omega) (fun v => by have := D.secondRails s v;omega)
    have u : D.key s 1 0 = 0 := by
      have := D.pivotBounds (k:=1) (by omega) (by omega)
      rw [y];unfold upright;split <;> omega
    have f := (D.border (k:=1) (by omega) (by omega)).mpr e
    by_cases w : a=1
    · have z := D.up (s:=s) f
      rw [u] at z
      exact ⟨1,.inl z,by unfold col;dsimp;split <;> omega⟩
    have z := D.down (s:=s) f
    rw [u,d] at z
    exact ⟨1+1,.inl z,by unfold col;dsimp;split <;> omega⟩
  have p := D.left.mainPin e
  rw [show Flank.land (r:=r) 1=1 by unfold Flank.land;omega] at p
  have := D.L.main_ok e
  exact ⟨1,.inr (.inr (.inl (.inl p))),by unfold col;dsimp;split <;> omega⟩

theorem east : ∃ i, D.network s (i,m-1) (1,m) ∧ col r a (i,m-1)=2*r+m := by
  have := D.sizes
  have := D.colour
  have := D.shade
  have := D.rp
  rcases D.R.freeSecond with e|e
  · obtain ⟨d,y⟩ := D.straight (s:=s) (k:=1) (i:=m-1)
      (fun v => by have := D.secondRails s v;omega) (fun v => by have := D.secondRails s v;omega)
    have u : D.key s 1 (m-1) = m := by
      have := D.pivotBounds (k:=1) (by omega) (by omega)
      rw [y];unfold upright;split <;> omega
    have f := (D.farBorder (k:=1) (by omega) (by omega)).mpr e
    by_cases w : (a+m)%2=1
    · have z := D.up (s:=s) f
      rw [u] at z
      exact ⟨1,.inl z,by simp only [col];split <;> omega⟩
    have z := D.down (s:=s) f
    rw [u,d] at z
    exact ⟨1+1,.inl z,by simp only [col];split <;> omega⟩
  have p := D.right.mainPin e
  rw [show Flank.land (r:=r) 1=1 by unfold Flank.land;omega] at p
  have := D.R.main_ok e
  exact ⟨1,.inr (.inr (.inl (.inr p))),by simp only [col];split <;> omega⟩

def port (k x d l y : Int) : Prop :=
  ∃ i j, D.network s (k,i) (l,y) ∧ D.network s (k,j) (l,y) ∧
    col r a (k,i)=x ∧ col r a (k,j)=x+d

theorem first (p : a=0) (lo : r+3<m) : D.port s 0 2 (2*r) 0 2 := by
  have := D.sizes
  have := D.T.edges
  have := D.topL
  have := D.front p lo
  obtain ⟨b,c⟩ := D.T.order (s:=false) (k:=0) (j:=2) (by
    exact ⟨by simp [face],by decide,by omega,.inr ⟨rfl,by omega⟩⟩)
  exact ⟨2,2-1,.inr (.inl (.inl c)),.inr (.inl (.inl b)),
    by simp only [col];split <;> omega,by simp only [col];split <;> omega⟩

theorem last (p : a=1) (lo : r+3<m) : D.port s r (r+3) (2*r) (r-1) (r+3) := by
  have := D.sizes
  have := D.B.edges
  have := D.botL
  have := D.end' p
  obtain ⟨b,c⟩ := D.B.order (s:=true) (k:=r) (j:=r+3) (by
    refine ⟨?_,by omega,by omega,.inr ⟨?_,by omega⟩⟩ <;> simp [face])
  exact ⟨r+3,r+3-1,.inr (.inl (.inr c)),.inr (.inl (.inr b)),
    by simp only [col];split <;> omega,by simp only [col];split <;> omega⟩

theorem third (p : m=r+3) : D.port s 0 0 (2*r+2) 0 1 := by
  have := D.sizes
  have := D.T.edges
  have := D.topL
  have := D.tight p
  obtain ⟨b,c⟩ := D.T.order (s:=false) (k:=0) (j:=1) (by
    exact ⟨by simp [face],by decide,by omega,.inr ⟨rfl,by omega⟩⟩)
  exact ⟨1-1,1,.inr (.inl (.inl b)),.inr (.inl (.inl c)),
    by simp only [col];split <;> omega,by simp only [col];split <;> omega⟩

end Thin.Fold.Design
