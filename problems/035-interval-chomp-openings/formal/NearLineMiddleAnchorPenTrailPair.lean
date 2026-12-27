import NearLineMiddleAnchorPenTrailShift
namespace NearPass.Anchor.Pen
open Interval NearRim Band Hall Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem safeMate (s : Size a c)
    (d : 2*a≤l) (e : l+1<u) (h : u<v) (k' : v<r) (b : r≤3*a)
    (n : pop P l r%2=0) (p : P z) (i : l≤z) (j : z<r) :
    ∃ y, l≤y ∧ y<r ∧ P y ∧ y≠z ∧
      (P l → P (l+1) → duo a c P z y l → duo a c P z y (l+1)) ∧
      (P v → P u → duo a c P z y v → duo a c P z y u) := by
  have := s.width
  obtain ⟨y,y1,y2,q,w,A,B⟩ : ∃ y, l≤y ∧ y<r ∧ P y ∧ y≠z ∧
      (P l → l+1=z ∨ l+1=y → l=z ∨ l=y) ∧ (P v → u=z ∨ u=y → v=z ∨ v=y) := by
    by_cases m : P l ∧ l+1=z
    · exact ⟨l,by omega,by omega,m.1,by omega,by intros;omega,by intros;omega⟩
    by_cases m' : P v ∧ u=z
    · exact ⟨v,by omega,by omega,m'.1,by omega,by intros;omega,by intros;omega⟩
    obtain ⟨y,r,t,g,a⟩ := popOther i j p n
    by_cases k : P l ∧ l+1=y ∧ l≠z
    · exact ⟨l,by omega,by omega,k.1,by omega,by intros;omega,by intro p;have : u≠z:=fun h=>m' ⟨p,h⟩;intros;omega⟩
    by_cases k' : P v ∧ u=y ∧ v≠z
    · exact ⟨v,by omega,by omega,k'.1,by omega,by intro p;have : l+1≠z:=fun h=>m ⟨p,h⟩;intros;omega,
        by intros;omega⟩
    refine ⟨_,r,t,g,a,?_,?_⟩
    · rintro h (e|e); exact False.elim (m ⟨h,e⟩);exact .inl (Classical.byContradiction fun w => k ⟨h,e,w⟩)
    rintro h (e|e);exact False.elim (m' ⟨h,e⟩);exact .inl (Classical.byContradiction fun w => k' ⟨h,e,w⟩)
  refine ⟨y,y1,y2,q,w,?_,?_⟩
  · intro p q h; have := A p; have := (duoBefore (by omega) (by omega)).mp h
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr q
  intro p q h; have := B p;have := (duoBefore (by omega) (by omega)).mp h
  exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr q

theorem Trail.pair (s : Size a c) (f : Trail a c l t P)
    (d : 2*a<x) (_r : x<3*a) (v : 2*a<y) (_h : y<3*a)
    (good : (x<2*a+l ∧ x%2=1 ∧ y=x+1) ∨ (2*a+l<x ∧ x<2*a+t ∧ x%2=0 ∧ y=x+1) ∨
      (2*a+t≤x ∧ 2*a+t≤y)) :
    Trail a c l t (duo a c P x y) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.low; have := f.high; have := f.odd; have := f.even; have := f.left; have := f.before
  refine ⟨duoFrame f.toFrame (by omega) (by omega),f.low,f.high,f.even,f.odd,f.left,f.before,
    fun z m n => (duoSame (by omega) (by omega) (by omega) (by omega)).trans (f.row z m n),
    fun z p => f.bound _ p.1.1,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr f.origin,
    fun p => f.gap p.1.1,?_,?_⟩
  · intro z b u o
    rw [duoBefore (by omega) (by omega),duoBefore (by omega) (by omega),f.pre _ b u o]
    exact and_congr_right (fun _=>by omega)
  intro z b u o
  rw [duoBefore (by omega) (by omega),duoBefore (by omega) (by omega),f.post _ b u o]
  exact and_congr_right (fun _=>by omega)

end
end NearPass.Anchor.Pen
