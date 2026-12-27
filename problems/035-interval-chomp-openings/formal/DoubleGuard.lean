import NarrowA
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

variable {m : Nat}
variable {J : Mark}

theorem Veil.twoSafe (s : Veil a c r m J) (d : r<x) (k : y≤r)
    (f : ∀ j, j<a → P j) (z : y<edge r m ∨ x≤r+1 ∨ r+3<x) :
    ¬J (duo a c P x y) := by
  have := s.coord; have := s.em
  have l : band r m P := fun _ _ u => f _ (by omega)
  have h : four r P := fun _ _ u => f _ (by omega)
  by_cases u : y<edge r m
  · exact fun v => s.single l h x ((s.fixed (.inl u)).mp v)
  rcases z with z|z|z
  · omega
  · have o : strip r m P=r+2-edge r m := popfull l
    have j : cut a c P x y := (beforeBot _ (by omega)).mpr ⟨f _ (by omega),by omega⟩
    have := s.lower (x:=x) (by omega) (by omega) (f _ (by omega))
    have := s.lower (by omega) (by omega) j
    intro g
    have p := (s.evenMark g (by unfold duo; unfold edge at *; omega)).2.1.1.2
    exact p (.inl (by omega))
  apply s.single _ _ y
  · intro j _ v
    exact (beforeBot _ (by omega)).mpr ⟨f _ (by omega),by omega⟩
  intro j _ v
  exact (beforeBot _ (by omega)).mpr ⟨f _ (by omega),by omega⟩

theorem Veil.late (s : Veil a c r m J) (f : Base a c r m P) (d : r<x) (u : x<a)
    (l : j≤r) (g : x≤j+r) (b : left a P j%2=0)
    (z : j≤x-m ∨ ∀ k, top a P k → k<m)
    (guard : j<edge r m ∨ x≤r+1 ∨ r+3<x) : failed a c J P x := by
  have := s.away; have := s.length; have := s.cm; have := s.size; have := s.eq
  let Q := duo a c P x j
  have cleared : endRow a Q := by
    intro k h
    have t := cutFloor f.toCeiling u h.1
    have v := cutFloor (f.stay x) (by omega) h
    rcases z with h0|h0
    · omega
    · have := h0 k h.1.1; omega
  have fld := ((f.stay x).stay j).field cleared
  have h : LowBoard a c r Q := by
    refine ⟨fld,?_⟩
    intro y t
    have := fld.bound _ t
    have := t.1.2; have := t.2; unfold D at *; omega
  have p : cut a c P x j := (beforeBot _ (by omega)).mpr ⟨f.floor _ (by omega),by omega⟩
  have := f.down; have := s.a0
  have := bd u (f.floor _ u) c
  have := bd (show j<a by omega) p c
  refine reply p ((s.lowTest h).mpr ⟨by unfold Q duo; omega,?_,
    s.twoSafe d l f.floor guard⟩)
  unfold Q duo
  rw [leftAfter s.toRange l (by omega),(chopL s.toRange d u).prefix l,b]

theorem Veil.rightSide (s : Veil a c r m J) (f : Base a c r m P) (d : r<x) (u : x<a)
    (g : pop (T a P) r x%2=0) : failed a c J P x := by
  have := s.away; have := s.coord; have := s.length; have := s.eq
  let Q := duo a c P x 0
  have p : cut a c P x 0 := (beforeBot _ f.posA).mpr ⟨f.floor _ f.posA,by omega⟩
  have z : endRow a Q := fun _ h => h.2 (.inr (.inr (by omega)))
  have h : SingleSide a c r m m Q := by
    refine ⟨((f.stay _).stay _).field z,by omega,?_⟩
    intro i k v; have := v.2; unfold D at *; omega
  have e : totalB a Q=pop (T a P) r x := by
    unfold totalB
    rw [Gap.add _ (j:=r) (by omega) (by omega),Gap.add _ (l:=r) (j:=x) (by omega) (by omega),
      pop0 (l:=0) (r:=r) (by intro i k v t; have := t.2; unfold D at *; omega),
      pop0 (l:=x) (r:=a) (by intro i k v t; have := t.1.2; unfold D at *; omega),
      Nat.add_zero,Nat.zero_add]
    apply popEq
    intro i v t
    exact ⟨fun w => w.1.1,fun w => ⟨⟨w,by unfold D; omega⟩,by unfold D; omega⟩⟩
  have := f.down; have := s.a0
  have := bd u (f.floor _ u) c; have := bd f.posA p c
  exact reply p ((s.side h).mpr ⟨by unfold Q duo; omega,by rw [e,g],
    s.twoSafe d (by omega) f.floor (.inl (by omega))⟩)

end
end Layers
