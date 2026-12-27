module

public import Lemma034.GardenPlan

@[expose] public section

namespace Chomp.Garden
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V A B C D E F G H W L P Q : Pool} {m N x y p q i j k z t h a b : Nat}
theorem Twin.little (q : Twin S W N i) : i<2 := by
  obtain ⟨_,_,_,_,_,_,_,_,t⟩ := q
  omega

theorem Twin.use (g : Numerical S m) (d : Down S U N) (r : Row S U)
    (h : ∀ i, High S U i ↔ W i)
    (q : Twin S W N (num N (low S U)%2)) : Losing S U := by
  obtain ⟨A,B,ab,u,c,e,t,k,w⟩ := q
  exact guard_ok g ⟨d,r,fun i => (h i).trans (t i),ab,c,e,u⟩ w k

theorem Mixed.use (g : Numerical S m) (d : Down S U N) (r : Row S U)
    (h : ∀ i, High S U i ↔ W i) (q : Mixed S W N) : ¬Losing S U := by
  obtain ⟨A,B,ab,u,c,e,t,k,w⟩ := q
  have v : Split S U A B N := ⟨d,r,fun i => (h i).trans (t i),ab,c,e,u⟩
  exact Soon.fails g (v.erase g k w)

theorem Adjust.use (g : Numerical S m) (d : Down S U N) (r : Row S U)
    (h : ∀ i, High S U i ↔ W i) (q : Adjust S W N) : ¬Losing S U := by
  obtain ⟨x,p,k,w,a,u,c⟩ := q
  have y := (h x).mpr w
  have z := c.little
  intro e
  by_cases b : num N (low S U)%2=k
  · apply losing_excludes e x y.1
    apply Twin.use g (d.cut g x) (r.cut x) (W:=fun i => W i ∧ i≠x)
    · exact fun i => (upper_minus g r y i).trans (and_congr (h i) Iff.rfl)
    rwa [lower_unchanged g d y,b]
  have f : low S U p := ⟨a,d.pred a.1.1 y.1.1 ((u _ w).mpr rfl)⟩
  have := d.lost g f
  apply losing_excludes e p ⟨f.2,a.1.2⟩
  apply Twin.use g (d.cut g p) (r.cut p) (W:=fun i => W i ∧ i≠x)
  · intro i
    rw [high_after,h]
    exact ⟨fun t => ⟨t.1,fun v => t.2 ((u _ t.1).mpr v)⟩,
      fun t => ⟨t.1,fun v => t.2 ((u _ t.1).mp v)⟩⟩
  rwa [show num N (low S (remove S U p))%2=k by omega]

theorem wipe (v : layout S U W E F) (c : clears S E p) (d : clears S F p) (i : Nat) :
    High S (remove S U p) i ↔ remove S W p i := by
  rw [high_after,v]
  exact ⟨fun b => ⟨b.1.resolve_right fun h => b.2 (h.elim (c i) (d i)),b.2⟩,
    fun b => ⟨.inl b.1,b.2⟩⟩

theorem Aim.use (g : Numerical S m) (d : Down S U N) (r : Row S U)
    (h : ∀ i, High S U i ↔ W i)
    (q : Aim S W N (num N (low S U)%2)) : Losing S U := by
  rcases q with a|⟨z,⟨p,a,b⟩,w⟩
  · exact Twin.use g d r h a
  have o : Over S U p := fun i t c => b _ ((h i).mp ⟨t,c⟩)
  rw [one_layer g d a o r,counted (N:=N) (fun i _ => h i)]
  exact ⟨z,w⟩

theorem Repairs.use (z : Repairs S W C D N) (g : Numerical S m) (d : Down S U N)
    (r : Row S U) (w : W x) (v : layout S U (fun i => W i ∧ i≠x) E F)
    (l : subset E C) (b : subset F D) : ¬Losing S U := by
  obtain ⟨p,a,c,f,⟨i,h,q,t⟩,j⟩ := z x w ((num N (low S U)+1)%2) (by omega)
  have u := d.pred a.1.1 (v.w i ⟨h,q⟩).1.1 t
  have := d.lost g ⟨a,u⟩
  intro e
  apply losing_excludes e p ⟨u,a.1.2⟩
  apply Aim.use g (d.cut g p) (r.cut p) (wipe v (c.sub l) (f.sub b))
  rwa [show num N (low S (remove S U p))%2=(num N (low S U)+1)%2 by omega]

end Chomp.Garden
