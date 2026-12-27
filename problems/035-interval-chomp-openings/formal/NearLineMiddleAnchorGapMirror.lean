import NearLineMiddleAnchorGapW
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Node.mirror (s : Size a c) (f : Node a c l v P)
    (d : a+(c-2)≤i) (u : i<2*a-1) (p : P i)
    (bad : ¬pairs (cut a c P i) (2*a+(c-2)) (2*a+k a c)) :
    cut a c P i (i-1) ∧ Node a c l v (duo a c P i (i-1)) ∧
      Changes a c P (duo a c P i (i-1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos; have := f.top; have := f.odd; have := f.mode
  obtain ⟨z,j,b,g,e,q⟩ : ∃ z,2*a+(c-2)≤z ∧ z<2*a+k a c ∧ z%2=0 ∧ z+1=i+a ∧ P z := by
    apply Classical.byContradiction;intro no
    apply bad
    intro z j b g
    have h := f.extra _ j b g
    unfold cut D
    constructor
    · rintro ⟨p,m⟩
      have n : z+1≠i+a := fun e=>no ⟨z,j,b,by omega,e,p⟩
      exact ⟨h.mp p,by omega⟩
    rintro ⟨p,m⟩;exact ⟨h.mpr p,by omega⟩
  have r : P (i-1) := by
    rw [show i-1=a+(i-1-a) by omega]
    exact Hall.forced s f.toFrame q (by omega) (by omega) (by omega) (by omega)
  let Q := duo a c P i (i-1)
  have count : above a Q+2=above a P :=
    duoCount p r (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have low : ∀ z,z<a+(c-2) → (Q z ↔ P z) :=
    fun _ l=>duoSame (by omega) (by omega) (by omega) (by omega)
  have low' : ∀ z,2*a≤z → z<2*a+(c-2) → (Q z ↔ P z) :=
    fun _ l u=>duoSame (by omega) (by omega) (by omega) (by omega)
  have h : ∀ z,a+k a c≤z → z<2*a → (Q z ↔ P z) :=
    fun _ l u=>duoSame (by omega) (by omega) (by omega) (by omega)
  have := f.eb
  refine ⟨survives r (by omega) (by omega),
    ⟨duoFrame f.toFrame (by omega) (by omega),f.pos,f.odd,f.top,?_,
      fun j d => (low _ (by omega)).mpr (f.row _ d),?_,by change above a Q%2=0;omega,
      fun z b v=>(h _ (by omega) v).trans (f.high _ b v),
      fun i d=>(low' _ (by omega) (by omega)).mpr (f.front _ d),fun p=>f.hole p.1.1,?_,
      fun b d=>(low' _ (by omega) (by omega)).mpr (f.edge b d),?_,fun z p=>f.roof _ p.1.1⟩,
    ⟨fun i d=>low _ (by omega),?_,fun i d=>low' _ (by omega) (by omega)⟩⟩
  · rcases f.mode with m|⟨v',l',p⟩
    · exact .inl m
    exact .inr ⟨v',l',(low' _ (by omega) (by omega)).mpr p⟩
  · unfold U; rw [popEq (Q:=P) (fun z _ v=>low z v)]; exact f.low
  · unfold T;rw [popEq (Q:=P) low'];exact f.even
  · apply f.extra.restrict (i:=z) (by omega) _ (by omega)
    intro w d v;rw [duoEq];apply and_congr_right;intro _;unfold D;omega
  intro n b u m absent g
  refine ⟨fun q => absent q.1.1,?_⟩
  apply g.drop (i:=i-1) (by omega) _ (by omega)
  intro w d v;rw [duoBefore (by omega) (by omega)];apply and_congr_right;intro _;omega

end
end NearPass.Anchor.Gap
