import CoastPassLagPair
namespace Screen.Coast.Narrow.Tandem
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000
variable {u v w : Nat}

theorem Strip.again (sz : Bounds a c k n) (h : Strip a c k n i j u v w P)
    (z : Nat) (g : link k n i j z) (p : P (3*a+z)) (q : P (3*a+(z+1)))
    (r : z+1<w ∨ k+v+2≤z) :
    ∃ u' v' w', Strip a c k n i j u' v' w' (duo a c P (3*a+z) (3*a+(z+1))) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  have :=h.ul;have :=h.un;have :=h.vn;have :=h.wn;have :=h.uo;have :=h.ve;have :=h.we
  have :=h.l;have :=h.m;have :=h.r;have :=h.o;have :=h.e
  rcases r with r|r
  · have l : 3≤z ∧ z<n ∧ (z<u → z%2=1) ∧ (v≤z → z%2=1) := by
      rcases g with e|e|e|e <;> omega
    refine ⟨min u z,max v (z+1),w,h.next sz z g p q (by omega) (by omega) (by omega)
      (by omega) h.wn ?_ ?_ h.we rfl (.inl ⟨by omega,rfl,rfl⟩)⟩
    · by_cases p : z<u
      · rw [Nat.min_eq_right (by omega)];exact l.2.2.1 p
      rw [Nat.min_eq_left (by omega)];exact h.uo
    by_cases p : v≤z
    · have :=l.2.2.2 p;rw [Nat.max_eq_right (by omega)];omega
    rw [Nat.max_eq_left (by omega)];exact h.ve
  have e : (z-k)%2=0 := by rcases g with e|e|e|e <;> omega
  exact ⟨u,v,min w (z-k),h.next sz z g p q h.ul h.un h.r (by omega) (by omega) h.uo h.ve
    (by rw [Nat.min_def];split <;> assumption) (by omega) (.inr ⟨r,rfl,rfl⟩)⟩

theorem Strip.mate (sz : Bounds a c k n) (h : Strip a c k n i j u v w P)
    (x : Nat) (l : 3≤x) (b : x≤a) (p : P (3*a+x)) (r : x+1<w ∨ k+v+2≤x) :
    ∃ y, cut a c P (3*a+x) y ∧
      ∃ u' v' w', Strip a c k n i j u' v' w' (duo a c P (3*a+x) y) := by
  have :=sz.sum;have :=sz.offset;have :=sz.l;have :=sz.w;have :=sz.e;have :=sz.odd
  have :=h.ul;have :=h.un;have :=h.vn;have :=h.wn;have :=h.uo;have :=h.ve;have :=h.we
  have :=h.l;have :=h.m;have :=h.r;have :=h.o;have :=h.e
  obtain ⟨z,g,t⟩:=h.oddPair sz x l (by omega) p
  have zw : 3≤z ∧ z<a ∧ (z+1<w ∨ k+v+2≤z) := by
    rcases g with g|g|g|g <;> omega
  rcases t with rfl|rfl
  · have q:=(h.pair _ g).mp p
    exact ⟨_,⟨q,by unfold D;omega⟩,h.again sz _ g p q zw.2.2⟩
  have q:=(h.pair _ g).mpr p
  refine ⟨_,⟨q,by unfold D;omega⟩,?_⟩
  rw [swapped]
  exact h.again sz _ g q p zw.2.2

#print axioms Strip.mate
end
end Screen.Coast.Narrow.Tandem
