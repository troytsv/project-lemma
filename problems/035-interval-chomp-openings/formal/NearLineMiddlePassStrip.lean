import NearLineMiddlePassDoubleSpec
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000

variable {q : Nat}

theorem Strip.stats (s : Size a c) (f : Strip a c q l r P) :
    above a P%2=1 ∧ pop P (3*a) (3*a+(c-2))%2=1 := by
  have := s.width;have := s.offset;have := s.odd;have := s.even
  have := f.start;have := f.odd;have := f.left;have := f.mid;have := f.right
  have e := shortTwo (P:=P) (i:=a) (l:=a+(c-1)) (r:=a+(c-1+q)) (j:=2*a)
    (by omega) (by omega) (by omega) (by
      intro z j h;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le j;rw [f.row _ (by omega)];omega)
  have g := shortTwo (P:=P) (i:=3*a+q) (l:=3*a+l) (r:=3*a+r) (j:=3*a+(c-2))
    (by omega) (by omega) (by omega) (by intro z j h;rw [f.strip _ (by omega)];omega)
  unfold above
  rw [Gap.add _ (l:=3*a) (j:=3*a+q) (by omega) (by omega),
    pop0 (l:=3*a) (by intro z j h p;have := (f.strip _ j).mp p;omega)]
  omega

theorem Strip.baseCourt (s : Size a c) (f : Strip a c q l r P)
    (g : Frame a c Q) (copy : ∀ z, z<3*a → (Q z ↔ P z))
    (roof : ∀ z, 3*a≤z → Q z → z<3*a+(c-2))
    (tip : Q (3*a+(c-3))) (odd : pop Q (3*a) (3*a+(c-2))%2=1) :
    Wing.Court a c Q := by
  have := s.width;have := s.offset;have := f.left;have := f.mid;have := f.right
  have ke : k a c=a+1-c := rfl
  refine ⟨g,fun _ _=>(copy _ (by omega)).mpr ((f.row _ (by omega)).mpr (by omega)),?_,
    (copy _ (by omega)).mpr ((f.row _ (by omega)).mpr (by omega)),?_,
    fun _ j h=>(copy _ h).trans (f.cols _ j h),roof,tip,odd⟩
  · intro z j h;obtain ⟨u,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
    exact (copy _ (by omega)).mpr ((f.row _ (by omega)).mpr (by omega))
  unfold above;rw [popEq (Q:=P) (by intro z j h;exact copy _ (by omega))]
  exact (f.stats s).1

theorem Strip.swap (s : Size a c) (f : Strip a c q l r P) (h : 3*a≤x) (p : P x) :
    ∃ Q y, Wing.Court a c Q ∧ Q y ∧ 3*a≤y ∧ (∀ z, z<3*a → (Q z ↔ P z)) ∧
    cut a c Q y=cut a c P x := by
  have := s.width;have := s.offset;have := s.even;have := f.odd
  have := f.left;have := f.mid;have := f.right
  let u := 3*a+(c-3)
  have ue : u=3*a+(c-3) := rfl
  have j := (f.strip _ h).mp p
  have roof := fun z l (p : P z)=>(f.strip _ l).mp p |>.2.1
  have parity := (f.stats s).2
  by_cases b : P u
  · exact ⟨P,x,f.baseCourt s f.toFrame (fun _ _=>Iff.rfl) roof b parity,p,h,fun _ _=>Iff.rfl,rfl⟩
  let Q : Board := fun z=>P z ∧ z≠x ∨ z=u
  have copy : ∀ z, z<3*a → (Q z ↔ P z) := by intro z l;unfold Q;rw [or_iff_left (by omega),and_iff_left (by omega)]
  have g : Frame a c Q := by
    refine ⟨⟨?_,by intro z j;omega,?_⟩,fun _ l h=>(copy _ (by omega)).mpr (f.base _ l h)⟩
    · rintro z (p|e)
      · exact f.field.1 _ p.1
      exact .inr (by omega)
    rintro z (p|e) v l d
    · refine .inl ⟨f.field.2.2 z p.1 v l d,?_⟩
      by_cases small : z<3*a
      · unfold D at d;omega
      have := roof _ (by omega) p.1;unfold D at d;omega
    subst z
    rcases d with rfl|d
    · exact .inr rfl
    apply (copy _ (by omega)).mpr
    by_cases n : v<a
    · exact f.base _ n l
    by_cases m : v<2*a
    · obtain ⟨y,rfl⟩:=Nat.exists_eq_add_of_le (show a≤v by omega)
      exact (f.row _ (by omega)).mpr (by omega)
    exact (f.cols _ (by omega) (by omega)).mpr (by omega)
  have bound : ∀ z, 3*a≤z → Q z → z<3*a+(c-2) := by
    rintro z j (v|e)
    · exact roof _ j v.1
    omega
  have v : Q u := .inr rfl
  have e : cut a c Q u=cut a c P x := by
    funext z;apply propext;unfold cut Q D
    by_cases y : P z
    · have y' : z<3*a+(c-2) := by by_cases l : 3*a≤z;exact roof _ l y;omega
      have : z≠u := fun h=>b (h ▸ y)
      simp only [y,true_and];omega
    exact iff_of_false (fun h=>h.2 (.inl (h.1.resolve_left (fun k=>y k.1)).symm)) (fun h=>y h.1)
  refine ⟨Q,u,f.baseCourt s g copy bound v ?_,v,by omega,copy,e⟩
  have j := dPop (a:=a) (c:=c) (l:=3*a) (r:=3*a+(c-2)) (by omega) (by omega) (by omega) v
  rw [e,dPop (by omega) (by omega) (by omega) p] at j
  omega


end
end NearPass.Index
