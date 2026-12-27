import GapPassLakeOther
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b u v : Nat} {P Q W R : Board}
set_option maxHeartbeats 1300000
set_option maxRecDepth 5000
open Current Current.Wide.Crest Current.Wide.Arch.CrestWord
namespace Bay
open Lake
variable {h : Nat} {f : Nat → Joint} {w z₀ : Tag}


variable (s : Bounds a c k m) (B : Pattern a c k m h r P)
include s B

theorem Pattern.central (p : P x)
    (v : (x=3*a+t ∧ 2≤t ∧ t≤r-2 ∧ t≠4 ∧ (t=2 ∨ ¬P (3*a+k+r))) ∨
      (x=3*a+k+t ∧ 1≤t ∧ t<h)) :
    Answer a c P x (3*a+(m+1)) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=B.u;have :=B.wave.lo;have :=B.wave.hi;have :=B.wave.en

  let R:=duo a c P x (3*a+(m+1))
  have d (j) (u : j<a) : R (2*a+j) ↔ j≤k+r ∧ x≠2*a+j := by
    unfold R;rw [duo_eq,B.d _ (by omega) (by omega)]
    unfold Gone D;omega
  have q (j) (u : j≤k) : R (3*a+j) ↔ j≠1 ∧ j≠4 ∧ x≠3*a+j ∧ j≠m+1 := by
    unfold R;rw [duo_eq,B.q _ u];unfold Gone D;omega
  have g (j) (l : 1≤j) (u : j≤m) : R (3*a+k+j) ↔ P (3*a+k+j) ∧ x≠3*a+k+j := by
    unfold R;rw [duo_eq]
    apply and_congr_right;intro p
    have jr : j≤r:=Nat.le_of_not_gt fun d=>B.top _ d u p
    have jh : j≠h:=by intro e;subst j;exact B.wave.miss p
    unfold Gone D;omega
  have commit (w : Tag) (e : Context.start 16 ∈ allowed w) (b : (w,Lake.blank,Lake.blank) ∈ arrows w)
      {F:Nat→Joint} (br: Bridge (joint a k R) F) (z : Good F w r) : Loss a c off R := by
    refine Bay.read (w:=w) (p:=Lake.blank) s ((B.f.keep s.toSize (by omega)).keep s.toSize (by omega))
      ?_ (by rw [show 2*a=2*a+0 by omega,d _ (by omega)];omega)
      ((q 0 (by omega)).mpr (by omega)) (by omega) B.u B.wave.en (sideLine s ?_ ?_) br e b ?_ z
    · intro y p;apply Nat.lt_of_not_ge;intro v;have :=B.cap y p.1.1 v;exact p.2 (by unfold D;omega)
    · rw [slotLit,q _ (by omega),d _ (by omega)];omega
    · intro j l u;rw [slotBoth,q _ u,d _ (by omega)];omega
    intro j l u
    simp only [joint,Lake.blank,Joint.mk.injEq,onB,offB]
    rw [q _ (by omega),d _ (by omega),g _ (by omega) u,Nat.add_assoc (2*a) k,d _ (by omega)]
    exact ⟨by omega,by omega,fun p=>B.top _ l u p.1,by omega⟩
  refine ⟨p,⟨(B.q _ (by omega)).mpr (by omega),by unfold D;omega⟩,?_⟩
  rcases v with ⟨rfl,l,u,e,o⟩|⟨rfl,l,u⟩
  · rcases o with rfl|o
    · have bm (j) (l:1≤j) (u:j≤4) : Glyph (joint a k R j) (j=3) True True True:=by
        exact glyph (by rw [q _ (by omega)];omega) (by rw [d _ (by omega),iff_true];omega)
          (by rw [g _ l (by omega),iff_true];exact ⟨B.wave.full _ l (by omega),by omega⟩)
          (by rw [Nat.add_assoc,d _ (by omega),iff_true];omega)
      have ve : Bridge (joint a k R) (special (joint a k R)):=by
        apply Bay.second <;> apply (bm _ (by omega) (by omega)).out <;> simp [behindH,solid]
      refine commit .side (by decide +kernel) (by decide +kernel) ve ?_
      apply Good.change (w:=.sidepair)
      · refine side (t:=1) B.wave (by omega) (by omega) ?_
        intro j l u
        by_cases j1:j=1
        · subst j;exact ⟨by simp [special,Profile.pair],by simp [special,Profile.pair],by simp [special,Profile.pair],by simp [special,Profile.pair]⟩
        by_cases j2:j=2
        · subst j;exact ⟨by simp [special,solid],by simp [special,solid],by simp [special,solid,B.wave.full 2 (by omega) (by omega)],by simp [special,solid]⟩
        rw [special,ite_eq_right j1,ite_eq_right j2]
        exact glyphAlt (by rw [q _ (rangeTw (by omega) (by omega))];unfold tw;repeat' first|omega|split)
          (by rw [d _ (by omega),iff_true];omega)
          (by rw [g _ l (by omega)];apply and_congr_right;intro _;omega)
          (by rw [Nat.add_assoc,d _ (by omega),iff_true];omega)
      · intro j u;exact List.mem_cons_of_mem (.side,Lake.blank,Lake.blank) u
      exact fun _ u=>u
    refine commit .pp (by decide +kernel) (by decide +kernel)
      (normal (.inr (onB.mpr ((g 1 (by omega) (by omega)).mpr ⟨B.wave.full _ (by omega) (by omega),by omega⟩))))
      (shortUpper (t:=tw t) B.wave ⟨by unfold tw;repeat' first|omega|split,by unfold tw;repeat' first|omega|split⟩
        (by unfold tw;repeat' first|omega|split) o ?_)
    intro j l u
    exact glyphAlt (by rw [q _ (rangeTw (by omega) (by omega))];unfold tw;repeat' first|omega|split) (by rw [d _ (by omega),iff_true];omega)
      (by rw [g _ l (by omega)];exact and_iff_left (by omega))
      (by rw [Nat.add_assoc,d _ (by omega),iff_true];omega)
  · refine commit .side (by decide +kernel) (by decide +kernel)
      (normal (.inl (onB.mpr ((q 2 (by omega)).mpr (by omega))))) ?_
    apply Good.change (w:=.sidepair)
    · refine side B.wave l u ?_
      intro j l u
      exact glyphAlt (by rw [q _ (rangeTw (by omega) (by omega))];unfold tw;repeat' first|omega|split) (by rw [d _ (by omega),iff_true];omega)
        (by rw [g _ l (by omega)];apply and_congr_right;intro _;omega)
        (by rw [Nat.add_assoc,d _ (by omega),iff_true];omega)
    · intro j u;exact List.mem_cons_of_mem (.side,Lake.blank,Lake.blank) u
    exact fun _ u=>u

#print axioms Pattern.central
end Bay
end
end Screen.DuoPass.FifthHigh
