import NearLineMiddlePassFlexSpec
import NearLineMiddleSwitchClose
import NearLineMiddleFringeReserveMax
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


theorem badWin (s : Size a c) (f : Flex a c i P) (d : Bad a c P) : ¬Loss a c off P := by
  have := s.width;have := s.offset;have := s.even;have := f.long s
  obtain ⟨q,v,l,o,b,h,e,t,w⟩:=d
  let j := c-1+q
  have jv : j=c-1+q := rfl
  let Q := cut a c P (a+j)
  have y : ∀ z, 3*a≤z → (Q z ↔ P z ∧ 3*a+q≤z ∧ z<3*a+j) := by
    intro z h;unfold Q cut;apply and_congr_right;intro _;unfold D;omega
  have cnt : pop Q (3*a) (3*a+(c-2))=pop P (3*a+q) (3*a+(c-2)) := by
    rw [Gap.add _ (j:=3*a+q) (by omega) (by omega),
      pop0 (l:=3*a) (by intro z l r p;have := (y _ l).mp p;omega),Nat.zero_add]
    apply popEq;intro z l h;rw [y _ (by omega)]
    exact and_iff_left (by omega)
  apply Hall.done (y:=a+j) (f.fullB _ (by omega) (by omega))
  apply Switch.law s (P:=Q) (q:=q) (v:=v)
  refine ⟨f.toFrame.keep (by omega),l,o,b,by omega,by omega,?_,?_,
    fun _ p h=>((y _ h).mp p).2,by omega,?_,?_⟩
  · intro z l h;unfold Q cut;rw [and_iff_right (f.fullB _ l h)];unfold D;omega
  · intro z l h;unfold Q cut;unfold D
    exact ⟨by omega,fun g=>⟨f.before s l (by omega),by omega⟩⟩
  · rw [Gap.add _ (j:=3*a+(c-1)) (by omega) (by omega),
      pop0 (l:=3*a+(c-2)) (by intro z l h p;exact f.pin ((show z=3*a+(c-2) by omega) ▸ p.1)),
      popfull (l:=3*a+(c-1)) (by
        intro z l h;rw [y _ (by omega)]; exact ⟨f.fullD _ l (by omega) (by omega),by omega⟩)]
    omega

  rcases w with w|⟨g,w⟩
  · left;intro z j h;rw [y _ j]
    by_cases t : 3*a+q≤z
    · rw [w _ t h];omega
    omega
  right;refine ⟨g,?_⟩;intro z j h;rw [y _ j]
  by_cases t : 3*a+q≤z
  · rw [w _ t h];omega
  omega

theorem flank (s : Size a c) (law : Anchor.Reserve.Law a c) : FlankLaw a c := by
  intro P i t f n j u e
  have := s.width;have := s.offset;have := s.even
  let q := t-(c-1)
  have qv : q=t-(c-1) := rfl
  by_cases h : LowParity a c t P%2=0
  · exact f.skip s (by omega) (by omega) e f.pin h
  have odd : pop P (3*a+q) (3*a+(c-2))%2=1 := by unfold LowParity at h;unfold q;omega
  obtain ⟨x,b,r,p,g,w⟩:=noSwitch s n (by omega) (by omega) (by omega) odd
  apply refute (y:=a+(c-1))
  let Q := duo a c P (a+t) (a+(c-1))
  have dline (z) (j : 3*a≤z) : Q z ↔ P z ∧ 3*a+q≤z ∧ z<3*a+(c-2) := by
    unfold Q;rw [duoEq];unfold D
    by_cases d : z=3*a+(c-2)
    · exact iff_of_false (fun p=>f.pin (d ▸ p.1)) (fun p=>f.pin (d ▸ p.1))
    exact and_congr_right (fun _=>by omega)
  have eq (z) (j : 3*a+q≤z) (h : z<3*a+(c-2)) : Q z ↔ P z :=
    (dline _ (by omega)).trans (and_iff_left ⟨j,h⟩)
  have empty (z) (j : 3*a≤z) (h : z<3*a+q) : ¬Q z := by rw [dline _ j];omega
  refine ⟨survives (f.fullB _ (by omega) (by omega)) (by omega) (by omega),law
    (P:=Q) (q:=q) ⟨duoFrame f.toFrame (by omega) (by omega),
      by omega,by omega,by omega,?_,?_,fun _ j p=>((dline _ j).mp p).2.2,?_,
      ⟨x,r,(eq _ (by omega) (by omega)).mpr p,runEarlier g (by omega) empty
        (fun _ l _=>eq _ l (by omega)),?_⟩⟩⟩
  · intro z j;unfold Q;rw [duoBefore (by omega) (by omega),
      and_iff_right (f.fullB _ (by omega) (by omega))];omega
  · intro z j h;unfold Q;rw [duoEq];unfold D
    exact ⟨by rintro ⟨_,_⟩;omega,fun q=>⟨f.before s j (by omega),by omega⟩⟩
  · rw [Gap.add _ (j:=3*a+q) (by omega) (by omega),pop0 empty,Nat.zero_add,popEq eq];exact odd
  rcases w with w|w
  · exact .inl ⟨w.1,fun _ l t p=>w.2 _ l t p.1.1⟩
  exact .inr ⟨w.1,w.2.1,fun p=>w.2.2.1 p.1.1,(eq _ (by omega) (by have :=w.2.1;omega)).mpr w.2.2.2⟩

#print axioms badWin
#print axioms flank

end
end NearPass.Index
