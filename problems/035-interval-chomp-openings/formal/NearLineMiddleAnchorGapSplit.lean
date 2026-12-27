import NearLineMiddleAnchorGapPen
import NearLineEdgeHingeEven
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem edgeEnd (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (sl : ShortLaw a c) (pl : ProtectedLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    (f : Hinge.Split a c r P) (g : Hinge.Shifted a c P) (one : P (2*a+k a c+1))
    (d : 3≤r) (edge : P (2*a+(c-3))) :
    ¬goodAt a c off P (2*a+1) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.odd;have := f.top
  let Q := duo a c P (2*a+1) (a+k a c)
  have eq : ∀ z,2*a≤z → z<2*a+k a c → (Q z ↔ P z ∧ z≠2*a+1) := by
    intro z l u;unfold Q;rw [duoBefore (by omega) (by omega)]
    exact and_congr_right (fun _=>and_iff_left (by omega))
  have B : ∀ z,a≤z → z<2*a → (Q z ↔ z≠a+k a c) := by
    intro z l v;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l
    unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (g.full one _ (by omega))];omega
  have o : Q (2*a) := (eq _ (by omega) (by omega)).mpr ⟨f.cols 0 (by omega),by omega⟩
  have gap : ¬Q (2*a+1) := fun p=>p.1.2 (.inl rfl)
  have two : Q (2*a+2) := (eq _ (by omega) (by omega)).mpr ⟨f.cols 2 (by omega),by omega⟩
  have e : Q (2*a+(c-3)) := (eq _ (by omega) (by omega)).mpr ⟨edge,by omega⟩
  have n : ¬Q (2*a+r) := fun p=>f.gap p.1.1
  have l : pairs Q (2*a+3) (2*a+r) := by
    intro z l u t;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤z by omega)
    rw [Nat.add_assoc,eq _ (by omega) (by omega),eq _ (by omega) (by omega),
      and_iff_right (f.cols _ (by omega)),and_iff_right (f.cols _ (by omega))]
    omega
  have cp : pairs Q (2*a+(r+1)) (2*a+k a c) := f.cp.byEq (by omega)
    (fun z l u=>(eq _ (by omega) (by omega)).trans (and_iff_left (by omega)))
  have rb : Ribbon Q (2*a+3) (2*a+(c-2)) := by
    apply Ribbon.join (i:=2*a+r) (Ribbon.block l (by omega)) _ (by omega) (by omega)
    apply Ribbon.join (i:=2*a+(r+1)) _ (Ribbon.block (cp.sub (Nat.le_refl _) (by omega) rfl) (by omega))
      (by omega) (by omega)
    exact Ribbon.empty (fun z l u p=>n (by rwa [show 2*a+r=z by omega]))
  have ec : T a Q (c-2)%2=0 := by
    have v := rb.even
    rw [show 2*a+3=2*a+2+1 by omega] at v
    unfold T;rw [Gap.add _ (j:=2*a+3) (by omega) (by omega),
      show 2*a+3=2*a+2+1 by omega,pop,ite_eq_left (show 2*a≤2*a+2 by omega),bit1 two,
      popSingle (by omega) (by omega) o (fun z l u p=>by have : z≠2*a+1 := fun t=>gap (t ▸ p);omega)]
    omega
  have t : Gate a c Q := ⟨o,gap,two,ec,e,.inl rb⟩
  intro ok
  apply done (survives (g.full one (k a c) (by omega)) (by omega) (by omega)) _ ok.2
  apply center s ll hl hh sl pl tl ol (l:=1) (P:=Q) _ (fun _=>useFront s (t.frontCase s ll hl hh sl pl tl ol))
  refine ⟨duoFrame f.toFrame (by omega) (by omega),by omega,rfl,by omega,
    fun i u=>(B _ (by omega) (by omega)).mpr (by omega),?_,fun z l u=>B z (by omega) u,
    fun i v=>by rw [show 2*a+i=2*a by omega];exact o,gap,ec,fun _=>e,
    cp.sub (by omega) (Nat.le_refl _) (by omega),?_⟩
  · intro z l u t;rw [B _ (by omega) (by omega),B _ (by omega) (by omega)];omega
  intro z p;have := f.bound _ p.1.1;have n:=p.2;unfold D at n;omega

theorem punctureLaw (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (sl : ShortLaw a c) (pl : ProtectedLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c) : Hinge.PunctureLaw a c := by
  intro P r x f d u
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.odd;have := f.top
  by_cases v : x%2=0
  · exact Hinge.Parcel.evenPuncture s ll hl f d u v
  have q : River a c r r P :=
    ⟨f.toFrame,by omega,f.odd,by omega,
      ⟨f.pos,by omega,f.odd,f.row _ (by omega),f.bp,f.center,f.high⟩,
      fun i v=>f.row _ (by omega),by intro i l r;omega,f.cols,f.gap,f.cp,
      fun z p=>by have := f.bound _ p;omega⟩
  by_cases w : x=1
  · subst x
    by_cases m : ¬P (2*a+k a c) ∧ ¬P (2*a+k a c+1)
    · exact q.reply s ll hl hh sl pl tl ol d u rfl (v:=2) (.inr ⟨rfl,rfl,m⟩)
    obtain ⟨g,t⟩: Hinge.Shifted a c P ∧ P (2*a+k a c+1) := by
      rcases f.style with no|g|j
      · exact False.elim (m ⟨no _ (by omega) (by omega),no _ (by omega) (by omega)⟩)
      · exact ⟨g,Classical.byContradiction (fun n=>m ⟨g.zero,n⟩)⟩
      obtain ⟨i,b,n⟩:=j.absent
      have x : r<i := Nat.lt_of_not_ge (fun g=>n (f.row _ g))
      exact False.elim (m ⟨fun p=>n (Hall.forced s f.toFrame p (by omega) (by omega) (by omega) (by omega)),
        fun p=>n (Hall.forced s f.toFrame p (by omega) (by omega) (by omega) (by omega))⟩)
    by_cases e : P (2*a+(c-3))
    · exact edgeEnd s ll hl hh sl pl tl ol f g t (by omega) e
    exact penEnd s ll hl hh sl tl ol f g t (by omega) e
  exact q.reply s ll hl hh sl pl tl ol d u (by omega) (v:=0) (.inl ⟨rfl,by omega⟩)

#print axioms punctureLaw
end
end NearPass.Anchor.Gap
