import NearLineMiddleAnchorExtDomino
namespace NearPass.Anchor.Spine
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000


theorem First.toWing (s : Size a c) (f : First a c h P) : Wing a c P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.top; have := f.odd
  refine ⟨f.toFrame,f.prefixB 0 (by omega),?_,f.stock,
    (f.lowC 0 (by omega)).mpr (by omega),?_,?_,?_,fun z p => by have := f.roof _ p; omega⟩
  · intro i l v o
    by_cases t : a+h≤i
    · exact f.shifted _ t v (by omega)
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show a≤i by omega)
    rw [Nat.add_assoc]
    exact iff_of_true (f.prefixB _ (by omega)) (f.prefixB _ (by omega))
  · intro i l v o
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤i by omega)
    rw [Nat.add_assoc,f.lowC _ (by omega),f.lowC _ (by omega)]; omega
  · intro i l v p; have := (f.lowC _ v).mp p; omega
  intro i j l p u q
  have := (f.lowC i (by omega)).mp p; have := (f.highC j u q).1; omega

theorem First.cMove (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (pl : ProtectedLaw a c)
    (f : First a c h P) (l : 0<i) (v : i<h) :
    won a c (cut a c P (2*a+i)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.top; have := f.odd
  obtain ⟨z,d⟩ : ∃ z, i=1 ∧ z=a+k a c+2 ∨ 1<i ∧ z=a+2*(c-1) := by
    by_cases w : i=1
    · exact ⟨_,.inl ⟨w,rfl⟩⟩
    exact ⟨_,.inr ⟨by omega,rfl⟩⟩
  have q := f.stock.high (z:=z) s (by omega) (by omega)
  apply Hall.done (survives q (by omega) (by omega))
  apply punct (h:=h) (l:=i) (z:=z) s ll hl hh sl pl
  refine ⟨duoFrame f.toFrame (by omega) (by omega),by omega,f.top,f.odd,l,v,d,
    fun j b => (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.prefixB _ b),
    (f.toWing s).bp.byEq (by omega) (fun y g t => duoSame (by omega) (by omega) (by omega) (by omega)),
    ⟨P,f.stock,?_⟩,?_⟩
  · intro y b w; change duo a c P (2*a+i) z y ↔ _
    rw [duoBefore (by omega) (by omega)]
    exact and_congr_right (fun _ => by omega)
  intro y b; change duo a c P (2*a+i) z y ↔ _
  rw [duoEq]
  by_cases g : y<2*a+k a c
  · obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le b
    rw [f.lowC _ (by omega)]; unfold D; omega
  apply iff_of_false _ (by omega)
  rintro ⟨p,_,t⟩
  have := f.roof y p; unfold D at t
  by_cases j : 3*a≤y
  · omega
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a+k a c≤y by omega)
  have := (f.highC _ (by omega) p).1; omega

theorem First.shorter (s : Size a c) (f : First a c h P) (l : 0<i) (v : i<h)
    (o : i%2=1) (g : Domino P (3*a) (3*a+i)) :
    First a c i (duo a c P (a+i) (a+i+1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.top; have := f.odd
  refine (f.toPacket.drop (j:=a+i+1) s f.top l v (.inl rfl) (by omega)).one l (by omega) o ?_ ?_
  · exact ((f.toWing s).bp.sub (by omega) (by omega) (by omega)).drop (i:=a+i)
      (by omega) (fun z l r => duoBefore (by omega) (by omega)) (by omega)
  exact g.copy (by omega) (fun z j r =>
    (f.toPacket.afterD s f.top l v (.inl rfl) j r).trans (and_iff_left (by omega)))

theorem First.change (s : Size a c) (f : First a c h P) (l : 2≤i) (v : i<h)
    (o : i%2=0) (g : P (3*a+(i-1))) (w : pairs P (3*a) (3*a+i)) :
    Second a c i i (duo a c P (a+i) (3*a+(i-1))) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.top; have := f.odd
  have u := f.toPacket.drop (j:=3*a+(i-1)) s f.top (by omega) v (.inr rfl) (by omega)
  have d : ¬duo a c P (a+i) (3*a+(i-1)) (a+i) := fun p => p.1.2 (.inl rfl)
  refine u.two l (by omega) (by omega) o o d d ?_ ⟨u.prefixB _ (by omega),u.prefixB _ (by omega)⟩
    ?_ ?_ (fun _ => ⟨?_,fun p => p.2 (.inl rfl)⟩)
  · intro z j t e
    obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show a≤z by omega)
    rw [Nat.add_assoc]; exact iff_of_true (u.prefixB _ (by omega)) (u.prefixB _ (by omega))
  · exact ((f.toWing s).bp.sub (by omega) (by omega) (by omega)).byEq (by omega)
      (fun z j r => duoSame (by omega) (by omega) (by omega) (by omega))
  · exact (w.sub (Nat.le_refl _) (by omega) rfl).byEq (by omega) (fun z j r =>
      (f.toPacket.afterD s f.top (by omega) v (.inr rfl) j (by omega)).trans
        (and_iff_left (by omega)))
  have e := w (3*a+(i-2)) (by omega) (by omega) (by omega)
  rw [show 3*a+(i-2)+1=3*a+(i-1) by omega] at e
  exact (f.toPacket.afterD s f.top (by omega) v (.inr rfl) (by omega) (by omega)).mpr
    ⟨e.mpr g,by omega⟩

end
end NearPass.Anchor.Spine
