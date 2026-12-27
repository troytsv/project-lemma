import NearLineMiddleSwitchCanRail
import NearLineMiddleSwitchHinge
namespace NearPass.Index
open Interval NearRim Hall Band
noncomputable section
variable {a c i j t b l m r x y z d w v h q : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

open Fold Switch


theorem canLaw (s : Size a c) : CanLaw a c := by
  intro P l f roof absent last eq lo odd hi gone al
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  classical
  let y:=if P (3*a-2) then 3*a-2 else 3*a-5
  have shape : (P (3*a-2) ∧ P (3*a-3) ∧ y=3*a-2) ∨
      (¬P (3*a-2) ∧ ¬P (3*a-3) ∧ y=3*a-5) := by
    by_cases p : P (3*a-2)
    · exact .inl ⟨p,eq.mpr p,ite_eq_left p⟩
    exact .inr ⟨p,mt eq.mp p,ite_eq_right p⟩
  have q : P y := by
    rcases shape with ⟨p,_,e⟩|⟨_,_,e⟩
    · exact e.symm ▸ p
    exact (f.fullC _ (by omega) (by omega)).mpr (by omega)
  let Q:=duo a c P (2*a+l) y
  have cRow : ∀ z,2*a≤z → z<3*a-3 → (Q z ↔ z≠2*a+l ∧ z≠3*a-4 ∧ z≠y) := by
    intro z b d;unfold Q;rw [duoBefore (by omega) (by omega),f.fullC _ b d];omega
  have dRow : ∀ z,3*a+k a c+l≤z → (Q z ↔ z<3*a+k a c+(c-6)) := by
    intro z j;unfold Q;rw [duoEq]
    constructor
    · rintro ⟨p,_⟩
      have :=f.noD s p (by omega) (roof z p)
      have n : z≠4*a-5 :=fun e=>absent (e ▸ p)
      omega
    intro v
    exact ⟨f.fullD _ (by omega) (by omega) (by omega),by unfold D;omega⟩
  have header : ∀ z,2*a+k a c≤z → z<2*a+k a c+(c-6) → Q z :=
    fun z j v=>(cRow _ (by omega) (by omega)).mpr (by omega)
  have quit : ¬Q (3*a-2) := by
    intro p;have w:=p.2;have g:=p.1.1;unfold D at w;rcases shape with ⟨_,_,e⟩|⟨d,_,_⟩
    · omega
    exact d g
  have endpt : Q (3*a-5) ↔ Q (3*a-3) := by
    rw [cRow _ (by omega) (by omega)]
    unfold Q;rw [duoBefore (by omega) (by omega)]
    rcases shape with ⟨_,p,e⟩|⟨_,p,e⟩
    · rw [and_iff_right p];omega
    exact iff_of_false (by omega) (fun h=>p h.1)
  have tail : pop Q (2*a+k a c) (3*a-1)%2=0 := by
    rw [Gap.add _ (j:=3*a-5) (by omega) (by omega),
      popfull (r:=3*a-5) (fun _ j v=>header _ j (by omega))]
    have en : pop Q (3*a-5) (3*a-1)%2=0 := by
      by_cases z:Q (3*a-5)
      · rw [Gap.add _ (j:=3*a-3) (by omega) (by omega),
          popSingle (x:=3*a-5) (by omega) (by omega) z (by
            intro i j v p;have := (cRow _ (by omega) v).mp p;omega),
          popSingle (x:=3*a-3) (by omega) (by omega) (endpt.mp z)
            (by intro i j v p; have : i≠3*a-2:=fun e=>quit (e ▸ p);omega)]
      rw [pop0 (by
        intro i j v p
        have : i≠3*a-2:=fun e=>quit (e ▸ p)
        have : i≠3*a-3:=fun e=>z (endpt.mpr (e ▸ p))
        have : i≠3*a-5:=fun e=>z (e ▸ p)
        have :=(cRow i (by omega) (by omega)).mp p;omega)]
    omega
  apply refute (y:=y)
  refine ⟨survives q (by omega) (by omega),?_⟩
  apply railLaw s (Switch.guarded s) (P:=Q) (l:=l) (h:=c-6)
  refine ⟨⟨duoFrame f.toFrame (by omega) (by omega),lo,odd,hi,
    fun _ b v=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.fullB _ b v),?_,header _ (by omega) (by omega),quit,
    fun p=>by have :=(cRow _ (by omega) (by omega)).mp p;omega,tail,
    al.byEq (by omega) (fun _ _ _=>(duoSame (by omega) (by omega) (by omega) (by omega))),?_⟩,
    by omega,by omega,by omega,header,?_,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr last,endpt,dRow⟩
  · intro z j v;rw [cRow _ j (by omega)];omega
  · intro z p
    have n : z≠3*a+(l-1):=fun e=>gone (e ▸ p.1.1)
    by_cases g:3*a+k a c+l≤z
    · have := (dRow _ g).mp p;omega
    have := p.1.2;unfold D at this;omega
  intro z j v;omega

#print axioms canLaw
end
end NearPass.Index
