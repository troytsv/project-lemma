import NearLineMiddleAnchorExtC
namespace NearPass.Anchor.Spine
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000


theorem Second.toCore (s : Size a c) (f : Second a c y r P)
    (b : a+2≤i) (l : i<a+(c-2)) (p : P i) (q : P j)
    (e : j=a+2*(c-1) ∨ i=a+(c-3) ∧ a+k a c≤j ∧ j<2*a-1)
    (w : 2≤x) (v : x≤y) (o : x%2=0) (k' : a+x≤i) (u : min r (i-a)≤x)
    (n : min r (i-a)%2=0) (d : a+x=i ∨ ¬P (a+x)) :
    Core a c x (min r (i-a)) (c-2) (duo a c P i j) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR
  have low := f.counts s
  have total : above a (duo a c P i j)+2=above a P :=
    duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have count : U a (duo a c P i j) (c-2)+1=U a P (c-2) :=
    popDrop (by omega) l p (fun z l r => by
      rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
  have last : duo a c P i j (2*a-1) :=
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.stock.high s (by omega) (by omega))
  refine ⟨⟨duoFrame f.toFrame (by omega) (by omega),w,by omega,o,u,n,by omega,?_,
      ((f.alignedB s).sub (Nat.le_refl _) (by omega) rfl).byEq (by omega)
        (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega)),?_⟩,
    by omega,by omega,by omega,last,by omega,
    popSingle (by omega) (by omega) last (by intros;omega),?_⟩
  · intro g; exact d.elim (fun r => g.1.2 (.inl r.symm)) (fun h => h g.1.1)
  · intro z l
    rw [duoEq]
    by_cases edge : z<2*a+k a c
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le l
      rw [f.lowC _ (by omega)]; unfold D; omega
    exact iff_of_false (fun ⟨p,w,q⟩ => by have := f.roof z p; unfold D at w q; omega) (by omega)
  have g := f.stock.count (i:=x) s (by omega)
  by_cases d : j<a+k a c+x
  · unfold H; rw [popEq (Q:=P) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))]
    unfold H at g; omega
  have rd : H a c (duo a c P i j) x+1=H a c P x :=
    popDrop (by omega) (by omega) q (fun z l r => by
      rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
  omega

theorem Second.toSep (s : Size a c) (f : Second a c y r P)
    (l : a+(c-2)≤i) (v : i<a+k a c) (p : P i) :
    Separate a c y r (duo a c P i (2*a-1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR
  have q := f.stock.high (z:=2*a-1) s (by omega) (by omega)
  have n := (f.counts s).2
  have total : above a (duo a c P i (2*a-1))+2=above a P :=
    duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have eq : ∀ t, t≤c-2 → H a c (duo a c P i (2*a-1)) t+1=c-1-t := by
    intro t g
    rw [←f.stock.count s g]
    exact popDrop (by omega) (by omega) q (fun z l r => by
      rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
  refine ⟨⟨duoFrame f.toFrame (by omega) (by omega),by omega,f.top,f.even,f.le,f.evenR,
    by omega,fun p => f.gap p.1.1,(f.alignedB s).byEq (by omega)
      (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega)),?_⟩,
    fun p => p.2 (.inl rfl),⟨y,by omega,by omega,by have := eq y (by omega); omega⟩,?_⟩
  · intro z l
    rw [duoEq]
    by_cases edge : z<2*a+k a c
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le l
      rw [f.lowC _ (by omega)]; unfold D; omega
    exact iff_of_false (fun ⟨p,w,q⟩ => by have := f.roof z p; unfold D at w q; omega) (by omega)
  intro t b d o
  unfold U at o
  rw [popEq (Q:=P) (fun z j r => duoSame (by omega) (by omega) (by omega) (by omega))] at o
  have := f.lowOdd s b d o
  have := eq t d; omega

theorem Second.highMove (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (f : Second a c y r P)
    (l : a+(c-2)≤i) (v : i<2*a) (p : P i) : won a c (cut a c P i) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.le; have := f.top; have := f.even; have := f.evenR
  by_cases b : i=2*a-1
  · subst i
    have q := f.stock.high (z:=a+2*(c-1)) s (by omega) (by omega)
    have g := separated s ll hl hh (f.toSep s (by omega) (by omega) q)
    rw [swapped] at g
    exact Hall.done (survives q (by omega) (by omega)) g
  by_cases d : i<a+k a c
  · exact Hall.done (survives (f.stock.high s (by omega) (by omega)) (by omega) (by omega))
      (separated s ll hl hh (f.toSep s l d p))
  have q := f.stock.edge s
  have g := anchor s ll hl hh (f.toCore s (x:=y) (by omega) (by omega) q p
    (.inr ⟨rfl,by omega,by omega⟩) (by omega) (by omega) (by omega) (by omega)
    (by omega) (by omega) (.inr f.gap))
  rw [swapped] at g
  exact Hall.done (survives q (by omega) (by omega)) g

end
end NearPass.Anchor.Spine
