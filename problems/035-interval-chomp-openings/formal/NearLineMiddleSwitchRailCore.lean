import NearLineMiddleSwitchRailC
namespace NearPass.Switch.Rails
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q u b1 h1 : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Anchor hiding Packet Wing
open Anchor.Spine
theorem Flat.toCore (s : Size a c) (f : Flat a c y r P)
    (b : a+2≤i) (l : i<a+(c-2)) (p : P i) (q : P j)
    (e : j=a+2*(c-1) ∨ a+(c-4)≤i ∧ a+k a c≤j ∧ j<2*a-1)
    (w : 2≤x) (v : x<y) (o : x%2=0) (k' : a+x≤i) (u : min r (i-a)≤x)
    (n : min r (i-a)%2=0) (d : a+x=i ∨ ¬P (a+x)) :
    Core a c x (min r (i-a)) (c-2) (duo a c P i j) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have :=f.le;have := f.top;have :=f.oddB;have :=f.evenR
  have low := f.counts s
  have total : above a (duo a c P i j)+2=above a P :=
    duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have count : U a (duo a c P i j) (c-2)+1=U a P (c-2) :=
    popDrop (by omega) l p (fun z l r => by
      rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
  have last : duo a c P i j (2*a-1) :=
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.stock.high s (by omega) (by omega))
  refine ⟨⟨duoFrame f.toFrame (by omega) (by omega),w,by omega,o,u,n,by omega,?_,
      ((f.aligned).sub (Nat.le_refl _) (by omega) rfl).byEq (by omega)
        (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega)),?_⟩,
    by omega,by omega,by omega,last,by omega,
    popSingle (by omega) (by omega) last (by intros;omega),?_⟩
  · intro g; exact d.elim (fun r => g.1.2 (.inl r.symm)) (fun h => h g.1.1)
  · intro z l
    rw [duoEq]
    by_cases edge : z<2*a+k a c
    · obtain ⟨t,rfl⟩ := Nat.exists_eq_add_of_le l
      rw [f.lowC _ (by omega)]; unfold D; omega
    exact iff_of_false (fun ⟨p,w,q⟩ => by
      have := f.roof z p; unfold D at w q
      by_cases e : z<3*a
      · have := f.highC _ (by omega) e p;omega
      omega) (by omega)
  have g := f.stock.count (i:=x) s (by omega)
  by_cases d : j<a+k a c+x
  · unfold H; rw [popEq (Q:=P) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))]
    unfold H at g; omega
  have rd : H a c (duo a c P i j) x+1=H a c P x :=
    popDrop (by omega) (by omega) q (fun z l r => by
      rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
  omega

theorem Flat.lowMove (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (ol : OriginLaw a c) (f : Flat a c y r P)
    (l : a≤z) (v : z<a+(c-2)) (p : P z) :
    Hall.Answer a c (Family a c) (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low;have :=f.le;have := f.top;have :=f.oddB;have :=f.evenR
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
  by_cases b : i=0
  · subst i
    apply Or.inl
    apply oddZero s ll f.toFrame p (t:=2) (by omega) (by omega)
    · exact ((f.aligned).sub (Nat.le_refl _) (by omega) rfl).even (by omega)
    · rw [f.stock.count s (by omega)]; omega
    exact ⟨1,by omega,⟨survives (f.prefixB 1 (by omega)) (by omega) (by omega),
      fun t w p => p.2 (.inl (by omega))⟩,rfl⟩
  by_cases j : i=1
  · subst i; exact .inl (f.afterOne s ol (by omega))
  by_cases e : i<r ∧ i%2=1
  · exact f.reply s (by omega) (by omega) (by omega) p
  have q := f.stock.high (z:=a+2*(c-1)) s (by omega) (by omega)
  apply Or.inl; apply Hall.done (survives q (by omega) (by omega))
  apply anchor s ll hl hh
  apply f.toCore s (x:=min r i) (by omega) (by omega) p q (.inl rfl)
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  by_cases t : i≤r
  · exact .inl (by omega)
  exact .inr (by rw [show min r i=r by omega]; exact f.first)

#print axioms Flat.lowMove
end
end NearPass.Switch.Rails
