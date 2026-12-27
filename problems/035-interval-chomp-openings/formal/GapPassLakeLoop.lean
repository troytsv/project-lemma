import GapPassLakeExit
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

theorem Pattern.shift (u : h<r) :
    cut a c P (2*a+k+r) (2*a+k+(r-1)) ∧
    Pattern a c k m h (r-2) (duo a c P (2*a+k+r) (2*a+k+(r-1))) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=B.u;have :=B.wave.lo;have :=B.wave.hi;have :=B.wave.en

  have :=B.wave.ev
  let T:=duo a c P (2*a+k+r) (2*a+k+(r-1))
  have g (z) (v : z≤m) : T (3*a+k+z) ↔ P (3*a+k+z) ∧ z≤r-2 := by
    unfold T;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega
  refine ⟨⟨(B.d _ (by omega) (by omega)).mpr (by omega),by unfold D;omega⟩,
    show Pattern a c k m h (r-2) T from ⟨(B.f.keep s.toSize (by omega)).keep s.toSize (by omega),
      by omega,⟨B.wave.lo,by omega,B.wave.ev,by omega,fun p=>B.wave.miss p.1.1,?_,?_⟩,
      ?_,?_,?_,fun _ p=>B.cap _ p.1.1,?_⟩⟩
  · intro j l u;exact (g j (by omega)).mpr ⟨B.wave.full _ l u,by omega⟩
  · intro j l u e;rw [g _ (by omega),g _ (by omega),B.wave.agree j l (by omega) e]
    exact and_congr_right fun _=>by omega
  · intro x l v;unfold T;rw [duo_eq,B.d _ l v];unfold Gone D;omega
  · intro j v;unfold T;rw [duo_eq,B.q _ v];unfold Gone D;omega
  · intro j l u p;exact Nat.not_le.mpr l ((g j u).mp p).2
  unfold ys
  rw [popEq (Q:=P) (by
    intro x l c;unfold T;rw [duo_eq];apply and_iff_left_of_imp;intro p
    have :=B.cap _ p (by omega);unfold Gone D;omega)]
  exact B.ev

theorem Pattern.together (l : h<i) (v : i≤r) (p : P (3*a+k+i)) :
    ∃ y, cut a c P (3*a+k+i) y ∧ Pattern a c k m h r (duo a c P (3*a+k+i) y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=B.u;have :=B.wave.lo;have :=B.wave.hi;have :=B.wave.en

  have :=B.wave.ev
  obtain ⟨j,d,y,e,q⟩ : ∃ j, j%2=0 ∧ ∃ y, ((i=j ∧ y=j-1) ∨ (i=j-1 ∧ y=j)) ∧ P (3*a+k+y) := by
    by_cases b : i%2=0
    · exact ⟨i,b,i-1,.inl ⟨rfl,rfl⟩,(B.wave.agree i l v b).mp p⟩
    exact ⟨i+1,by omega,i+1,.inr ⟨by omega,rfl⟩,(B.wave.agree _ (by omega) (by omega) (by omega)).mpr p⟩
  let T:=duo a c P (3*a+k+i) (3*a+k+y)
  have g (z) (v : z≤m) : T (3*a+k+z) ↔ P (3*a+k+z) ∧ z≠j ∧ z≠j-1 := by
    unfold T;rw [duo_eq];apply and_congr_right;intro _;unfold Gone D;omega
  refine ⟨_,⟨q,by unfold D;omega⟩,show Pattern a c k m h r T from
    ⟨(B.f.keep s.toSize (by omega)).keep s.toSize (by omega),
     B.u,⟨B.wave.lo,B.wave.hi,B.wave.ev,B.wave.en,fun p=>B.wave.miss p.1.1,?_,?_⟩,
     ?_,?_,fun z l u p=>B.top z l u p.1.1,fun _ p=>B.cap _ p.1.1,?_⟩⟩
  · intro j l u;exact (g j (by omega)).mpr ⟨B.wave.full _ l u,by omega⟩
  · intro j l u e;rw [g _ (by omega),g _ (by omega),B.wave.agree j l u e]
    exact and_congr_right fun _=>by omega
  · intro x l u;unfold T;rw [duo_eq,B.d _ l u];unfold Gone D;omega
  · intro j v;unfold T;rw [duo_eq,B.q _ v];unfold Gone D;omega
  unfold ys
  rw [popEq (Q:=P) (by
    intro x l c;unfold T;rw [duo_eq];apply and_iff_left_of_imp;intro p
    have :=B.cap _ p (by omega);unfold Gone D;omega)]
  exact B.ev

theorem Pattern.twice (l : 4*a≤x) (p : P x) :
    ∃ y, cut a c P x y ∧ Pattern a c k m h r (duo a c P x y) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=B.u;have :=B.wave.lo;have :=B.wave.hi;have :=B.wave.en

  have :=B.cap _ p l
  have e:=B.ev;unfold ys at e
  obtain ⟨y,b,u,q,d⟩:=popOther (by omega) (by omega) p e
  let T:=duo a c P x y
  have cz (z) (l : z<4*a) : T z ↔ P z := by
    unfold T;rw [duo_eq];apply and_iff_left;unfold Gone D;omega
  refine ⟨_,⟨q,by unfold D;omega⟩,show Pattern a c k m h r T from
    ⟨(B.f.keep s.toSize (by omega)).keep s.toSize (by omega),
     B.u,⟨B.wave.lo,B.wave.hi,B.wave.ev,B.wave.en,fun p=>B.wave.miss p.1.1,?_,?_⟩,
     fun z l u=>(cz _ (by omega)).trans (B.d _ l u),
     fun j v=>(cz _ (by omega)).trans (B.q _ v),
     fun z l u p=>B.top z l u p.1.1,fun _ p=>B.cap _ p.1.1,?_⟩⟩
  · intro j l u;exact (cz _ (by omega)).mpr (B.wave.full _ l u)
  · intro j l u e;rw [cz _ (by omega),cz _ (by omega)];exact B.wave.agree _ l u e
  have w:=dropTwo (a:=a) (c:=c) (l:=4*a+k+1) (b:=5*a) p q d.symm
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)
  unfold ys T;unfold duo at w ⊢;omega

#print axioms Pattern.shift
#print axioms Pattern.together
#print axioms Pattern.twice

end Bay
end
end Screen.DuoPass.FifthHigh
