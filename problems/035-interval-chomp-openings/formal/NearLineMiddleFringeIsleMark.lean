import NearLineMiddleFringeIsleTwin
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Fold Switch
theorem Flex.isleMark (s : Size a c) (f : Flex a c i P)
    (l : 3*a-3≤z) (r : z<3*a+(c-2)) : Flex a c i (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.long s;have :=f.hi
  refine ⟨⟨f.toFrame.keep (by omega),f.lo,f.hi,f.odd,
    fun x j v=>survives (f.fullB _ j v) (by omega) (by omega),?_,?_⟩,
    f.wide,fun p=>f.pin p.1,fun x p=>f.roof _ p.1⟩
  · intro x j v;rw [cut,f.fullC x j v];unfold D;omega
  intro x j v h
  exact survives (f.fullD _ j v h) (by omega) (by omega)

theorem IsleSix.dropD (s:Size a c) (f:IsleSix a c i P) (l:3*a≤z) (v:z<3*a+(c-2)) :
    IsleSix a c i (cut a c P z):=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  exact ⟨f.isleMark s (by omega) v,f.short,fun p=>f.blank p.1,
    survives f.y (by omega) (by omega),survives f.x (by omega) (by omega)⟩

theorem fullOpen (s:Size a c) (os:OpenSix a c) (hs:H6Law a c)
    (l:k a c+3≤i) (v:i<a-4) (o:Inner c t) : LowDLaw a c i 7 t false:=by
  intro P f y g h d
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=f.pos;have :=f.edge
  let M:=cut a c P (3*a+y)
  let Q:=duo a c P (3*a+y) (3*a-3)
  have m:Flex a c i M:=(show Flex a c i P from ⟨f.toCore,l,f.stamp.not .p rfl,f.limit⟩).isleMark s
    (by omega) (by omega)
  have ne:y≠t:=by have :=(f.gap _ (by omega) (by omega)).mp d.1;omega
  have r:∀ z,3*a+1≤z → z<3*a+(c-2) → (M z ↔ z≠3*a+t ∧ z≠3*a+y):=by
    intro z l v
    unfold M cut;rw [f.gap _ (by omega) v];unfold D;omega
  by_cases b:Special c (min y t) (max y t)
  · exact badWin s m (twinBad s (w:=1) (by omega) rfl (by omega) (by omega)
      (by omega) h ne r b) d.2
  have u:IsleSix a c i Q:=⟨m.isleMark s (by omega) (by omega),v,fun p=>p.2 (.inl rfl),
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.stamp.has .y rfl),
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.stamp.has .x rfl)⟩
  apply Hall.done (y:=3*a-3) (survives (f.stamp.has .z rfl) (by omega) (by omega)) _ d.2
  have tail:∀ z,3*a+1≤z → z<3*a+(c-2) → (Q z ↔ z≠3*a+t ∧ z≠3*a+y):=by
    intro z l v;rw [←r _ l v];exact ⟨And.left,fun p=>survives p (by omega) (by omega)⟩
  rcases sixTwin s u (w:=1) (by omega) rfl (by omega) g o h ne (by omega)
    (fun p=>f.stamp.not .o rfl p.1.1) (by intro z l d;omega) tail b with j|j
  · exact hs j
  exact os u j

#print axioms fullOpen

end
end NearPass.Index
