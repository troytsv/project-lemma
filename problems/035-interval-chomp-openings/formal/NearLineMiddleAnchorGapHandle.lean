import NearLineMiddleAnchorGapGate
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Gate.frontCase (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (sl : ShortLaw a c) (_pl : ProtectedLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c) (g : Gate a c P) : HandleFront a c P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  intro Q f b e u eq r y l v t
  have p := g.copy s eq
  obtain ⟨h,o⟩:=p.cut s f b e u r l v t
  have d := p.dart s h (fun _ j m=>duoSame (by omega) (by omega) (by omega) (by omega)) t
  exact done (survives (u _ (by omega) (by omega)) (by omega) (by omega))
    (branchTwo s ll hl hh sl tl ol h d o)

theorem useFront (s : Size a c) (g : HandleFront a c P) : Handle a c P := by
  intro Q f eq
  exact g f.toFrame f.low (f.node s).eb (fun z b u=>(f.high _ (by omega) u).mpr (by omega)) eq f.roof

theorem gate (s : Size a c) (d : 3≤x) (u : x<c-3)
    (g : ∀ i,i<c-2 → (P (2*a+i) ↔ i≠1 ∧ i≠x)) : Gate a c P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have r : ∀ z,2*a≤z → z<2*a+(c-2) → (P z ↔ z≠2*a+1 ∧ z≠2*a+x) := by
    intro z b t;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le b;rw [g _ (by omega)];omega
  refine ⟨(g 0 (by omega)).mpr (by omega),fun p=>((g 1 (by omega)).mp p).1 rfl,
    (g 2 (by omega)).mpr (by omega),?_,(g _ (by omega)).mpr (by omega),?_⟩
  · have v : pop P (2*a) (2*a+x)+1=2*a+x-2*a :=
      Spine.missingCount (i:=2*a+1) (by omega) (by omega)
        (by intro z l v; rw [r _ l (by omega)];omega)
    have w : pop P (2*a+x) (2*a+(c-2))+1=2*a+(c-2)-(2*a+x) :=
      Spine.missingCount (i:=2*a+x) (by omega) (by omega)
        (by intro z l v;rw [r _ (by omega) v];omega)
    unfold T;rw [Gap.add _ (j:=2*a+x) (by omega) (by omega)];omega
  by_cases e : x%2=0
  · exact .inr ⟨x,by omega,u,e,g⟩
  left
  apply Ribbon.join (i:=2*a+x) _ _ (by omega) (by omega)
  · apply Ribbon.block _ (by omega)
    intro z l v n;rw [r _ (by omega) (by omega),r _ (by omega) (by omega)];omega
  apply Ribbon.join (i:=2*a+x+1) _ _ (by omega) (by omega)
  · exact Ribbon.empty (by intro z l v;rw [r _ (by omega) (by omega)];omega)
  apply Ribbon.block _ (by omega)
  intro z l v n;rw [r _ (by omega) (by omega),r _ (by omega) (by omega)];omega

theorem handled (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (sl : ShortLaw a c) (pl : ProtectedLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    {P : Board} {x : Nat} (d : 3≤x) (u : x<c-3)
    (g : ∀ i,i<c-2 → (P (2*a+i) ↔ i≠1 ∧ i≠x)) : Handle a c P :=
  useFront s ((gate s d u g).frontCase s ll hl hh sl pl tl ol)

theorem frontP (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (sl : ShortLaw a c) (pl : ProtectedLaw a c) (tl : TwoRowsLaw a c) (ol : OriginLaw a c) :
    FrontLaw a c := by
  intro P x f b t low eq special
  apply front s ll hl hh sl pl f b t low eq
  by_cases e : x=2
  · exact special e
  apply Gate.frontCase s ll hl hh sl pl tl ol
  apply gate s (by omega) t
  intro i u;rw [eq _ (by omega)];omega

#print axioms handled
#print axioms frontP
end
end NearPass.Anchor.Gap
