import GapPassLakeN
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


theorem Pattern.north (s:Bounds a c k m) (B:Pattern a c k m h h P)
    (b:8≤h) (p:P (2*a+k+h)) : Answer a c P (2*a+k+h) (3*a+k+5):=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=s.odd;have :=s.e;have :=B.wave.ev;have :=B.u
  let R:=duo a c P (2*a+k+h) (3*a+k+5)
  have d (j) (u:j<a): R (2*a+j) ↔ j<k+h:=by
    unfold R;rw [duo_eq,B.d _ (by omega) (by omega)];unfold Gone D;omega
  have q (j) (u:j≤k): R (3*a+j) ↔ j≠1 ∧ j≠4:=by
    unfold R;rw [duo_eq,B.q _ u];unfold Gone D;omega
  have g (j) (l:1≤j) (u:j≤m): R (3*a+k+j) ↔ j<h ∧ j≠5:=by
    unfold R;rw [duo_eq];unfold Gone D
    exact ⟨fun p=>by have :=p.2;omega,fun z=>⟨B.wave.full _ l z.1,by omega⟩⟩
  have cap (x) (p:R x):x<4*a:=by
    apply Nat.lt_of_not_ge;intro l;have :=B.cap _ p.1.1 l;exact p.2 (by unfold D;omega)
  have f:Current.Wide.Arch.Ready a c R:=(B.f.keep s.toSize (by omega)).keep s.toSize (by omega)
  have v:Line a k m 7 R:=rightLine s (by intro j l u;rw [slotBoth,q _ u,d _ (by omega)];omega)
  have z:Profile.tip a R=Profile.right:=by
    simp only [Profile.tip,Profile.right,Tip.mk.injEq,onB,offB]
    exact ⟨(d 0 (by omega)).mpr (by omega),(q 0 (by omega)).mpr (by omega),fun p=>Nat.lt_irrefl _ (cap _ p)⟩
  obtain ⟨i,ik⟩:∃ i, m+(1+2*i)=k := ⟨(k-m)/2,by omega⟩
  obtain ⟨n,bn⟩:∃ n, 3+2*n+3=m := ⟨(m-6)/2,by omega⟩
  refine ⟨p,⟨B.wave.full _ (by omega) (by omega),by unfold D;omega⟩,
    (lowerBoard s.toSize (CrestWord.certify ik bn) f (fun x p=>Nat.le_of_lt (cap x p))).mp (calculate.mpr ?_)⟩
  rw [z,v i ik];refine bootN b B.wave.ev (by omega) ?_
  intro j l u
  unfold Nline
  have t:=d j (by omega)
  have v:=d (k+j) (by omega)
  have r:=g _ l (by omega)
  have w:=q j (by omega)
  rw [←Nat.add_assoc] at v
  repeat' first | split | (simp [joint,Lake.blank,solid,behindH,Profile.first,onB,offB,v,t,r,w] <;> omega)
#print axioms Pattern.north
end Bay
end
end Screen.DuoPass.FifthHigh
