import NearLineMiddlePassChipRow
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

variable {tip δ : Bool}

theorem Chip.xPair (s : Size a c) (f : Chip a c i n t tip P) (g : ¬P (3*a)) :
    Quiet a c P (3*a-1) := by
  have := s.width;have := s.offset;have := s.even;have := f.pos;have := f.edge
  let Q := duo a c P (3*a-1) (a+(c-2))
  have bound : ∀ z, Q z → z<2*a+(c-2) ∨ 3*a+(c-2-(c-1))≤z ∧ z<3*a+(c-2) := by
    intro z h
    have := h.1.2;have := h.2;unfold D at *;omega
  have row : ∀ z, 2*a≤z → z<2*a+(c-2) → Q z := by
    intro z l h;exact ⟨⟨f.before s l (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  apply refute (y:=a+(c-2))
  refine ⟨survives (f.fullB _ (by omega) (by omega)) (by omega) (by omega),?_⟩
  refine (common s).mid (P:=Q) (j:=c-2) (duoFrame f.toFrame (by omega) (by omega)) (by omega)
    (by unfold k;omega) ?_ (fun _ j=>row _ (by omega) (by omega)) bound ?_ ?_ ?_
  · intro z j;unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (f.fullB _ (by omega) (by omega))];omega
  · unfold T
    rw [Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega),popfull row,
      pop0 (by intro z l h p;have := bound _ p;omega)]
    omega
  · have j := cutCount (l:=3*a+1) (r:=3*a+(c-2)) (x:=3*a+t) (P:=Q) (by omega) (by omega)
      (by intro z j h;unfold Q;rw [duoEq,and_iff_left (by unfold D;omega),f.gap _ (by omega) h])
    rw [Gap.add _ (j:=3*a+1) (by omega) (by omega),
      pop0 (l:=3*a) (by intro z l h p;exact g ((show z=3*a by omega) ▸ p.1.1))]
    omega
  rw [pop0 (by intros;omega)]

theorem Chip.erase (s : Size a c) (f : Chip a c i n t tip P)
    (l : 3*a-3≤x) (u : x≤3*a ∨ x=4*a-5)
    (st : Stamp a c (cut a c P x) m)
    (e : i=a-4 → (δ=true ↔ tip=true ∧ x≠4*a-5)) :
    Chip a c i m t δ (cut a c P x) := by
  have := s.width;have := s.offset;have := f.hi
  have d : ∀ z, z<4*a-5 → z<3*a-3 ∨ 3*a<z → (cut a c P x z ↔ P z) :=
    fun _ _ _=>and_iff_left (by unfold D;omega)
  refine ⟨⟨f.toFrame.keep (by omega),f.lo,f.hi,f.odd,
    fun _ j k=>(d _ (by omega) (by omega)).mpr (f.fullB _ j k),
    fun _ j k=>(d _ (by omega) (by omega)).trans (f.fullC _ j k),?_⟩,f.pos,f.edge,st,
    fun _ j k=>(d _ (by omega) (by omega)).trans (f.gap _ j k),?_,fun _ p=>f.limit _ p.1⟩
  · intro z j h t
    have := f.odd;have := s.odd
    exact (d _ (by by_cases b : i=a-4;have := t b;omega;omega) (by omega)).mpr (f.fullD _ j h t)
  intro h;rw [e h,cut,f.top h];apply and_congr_right;intro _;unfold D;omega

theorem Chip.flag (s : Size a c) (f : Chip a c i n t tip P) (b : Flag)
    (e : b≠.p) (d : cleared n m b) :
    Chip a c i m t tip (cut a c P (atPoint a c b)) := by
  have := s.width;have := s.offset
  have z : atPoint a c b≤3*a := by cases b <;> simp [atPoint] at * <;> omega
  have := (atBound s b).1
  exact f.erase s (atBound s b).1 (.inl z) (f.stamp.after s b d) (fun _=> (and_iff_left (by omega)).symm)

theorem Chip.dropT (s : Size a c) (f : Chip a c i n t true P) :
    Chip a c i n t false (cut a c P (4*a-5)) := by
  have := s.width;have := s.offset
  apply f.erase s (by omega) (.inr rfl) _ (fun _=>by simp)
  exact f.stamp.preserves (fun _ l h v=>and_iff_left (by unfold D;omega))

#print axioms Chip.dropT

end
end NearPass.Index
