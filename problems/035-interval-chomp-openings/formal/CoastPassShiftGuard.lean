import CoastPassShiftSignal
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

open Screen.DuoPass.Y.Jump Screen.DuoPass.Y.Cycle
namespace Shift

theorem guard (s : Bounds a c k n) (v : Shift a n i j t P) (f : Room a c (3*a) P) :
    ¬goodAt a c off P (3*a+1) := by
  intro h
  have :=v.tl;have :=v.tu;have :=v.u;have :=v.il;have :=v.ij;have :=v.ev;have :=v.o
  have :=s.sum;have :=s.offset;have :=s.e;have :=s.w;have :=s.l;have :=s.odd
  let R := cut a c P (3*a+1)
  have g : Room a c (3*a) R :=
    ⟨f.toReady.keep s.toSize (by omega),fun _ v t=>⟨f.haveAt _ v t,by unfold D;omega⟩⟩
  have cap : ∀ z, R z → z≤4*a := by
    intro z p
    by_cases x : z≤4*a
    · omega
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 4*a≤z by omega)
    have :=(v.top i).mp p.1;have :=p.2;unfold D at this;omega
  have q (z) (v : z<a) : R (3*a+z) ↔ P (3*a+z) ∧ z≠1 := by
    unfold R cut;apply and_congr_right;intro;unfold D;omega
  have high :=v.upper
  have eq (z) (h : j≤z) (v : z<a) : R (3*a+z) ↔ z≠j ∧ z≠n-1 ∧ z≠a-1 := by
    rw [q _ v,high _ h v];omega
  have n' : pop (CrestPass.hole a R) (n+1) (k+1)=0 := by
    apply pop0;intro z h v d;unfold CrestPass.hole at d;rw [eq _ (by omega) (by omega)] at d;omega
  obtain ⟨r,eq'⟩ : ∃ r, n+(1+2*r)=k := ⟨(k-n)/2,by omega⟩
  obtain ⟨pN,b⟩ : ∃ pN, 3+2*pN+3=n := ⟨(n-6)/2,by omega⟩
  have z : (CrestRead.outside n (Profile.slot a R) r 3,0) ∈ rim := by
    rw [←n',←eq',←Nat.zero_add (pop _ _ _)]
    rw [←eq'] at n'
    refine runOut r (.head _) (by omega) ?_ (by omega)
    intro i t v;unfold Profile.slot
    rw [onB.mpr (g.haveAt (2*a+i) (by omega) (by omega))]
    cases ink R (3*a+i) <;> decide
  simp [rim] at z
  have h1 := (lowerBoard s.toSize (CrestWord.certify eq' b) g.toReady cap).mpr h.2
  have q0 : R (3*a) := (q 0 (by omega)).mpr ⟨v.low 0 (by omega),by omega⟩
  have v.top' : R (4*a) := ⟨(v.top 0).mpr (by omega),by unfold D;omega⟩
  rw [calculate,Profile.tip,onB.mpr (g.haveAt (2*a) (by omega) (by omega)),onB.mpr q0,onB.mpr v.top'] at h1
  let F := joint a k R
  have j' (x) (l : 1≤x) (r : x<n) : F x=⟨ink R (3*a+x),true,true,true⟩ := by
    unfold F joint
    rw [onB.mpr (g.haveAt (2*a+x) (by omega) (by omega)),
      onB.mpr (g.haveAt (2*a+k+x) (by omega) (by omega)),Nat.add_assoc (3*a),
      onB.mpr ((eq (k+x) (by omega) (by omega)).mpr (by omega))]
  have bits (x) (l : 2≤x) (b : x<n) : F x=solid ∨ F x=behindH := by
    rw [j' _ (by omega) b];cases ink R (3*a+x) <;> decide
  have hh (x) (g : j≤x) (b : x+2≤n) : F x=solid ↔ x≠j := by
    rw [j' _ (by omega) (by omega)];simp only [solid,Joint.mk.injEq,onB,and_true,eq _ g (by omega)];omega
  have pp (x) (vv : 2≤x) (g : x<j) (e : (x<i ∧ x%2=0) ∨ (i<x ∧ x%2=1)) : F x=F (x+1) := by
    rw [j' _ (by omega) (by omega),j' _ (by omega) (by omega)]
    have w :=v.paired _ vv g e
    rw [Nat.add_assoc] at w
    have p : R (3*a+x) ↔ R (3*a+(x+1)) := by rw [q _ (by omega),q _ (by omega),w];apply and_congr_right;intro;omega
    unfold ink;rw [propext p]

  have x : F n=Profile.first := by
    unfold F joint
    rw [onB.mpr (g.haveAt (2*a+n) (by omega) (by omega)),
      onB.mpr (g.haveAt (2*a+k+n) (by omega) (by omega)),Nat.add_assoc (3*a) k,
      onB.mpr ((eq n (by omega) (by omega)).mpr (by omega)),
      offB.mpr (mt (eq (k+n) (by omega) (by omega)).mp (by omega))]
    rfl
  have y : F (3+2*pN+2)=behindH := by
    rw [j' _ (by omega) (by omega),offB.mpr (mt (eq _ (by omega) (by omega)).mp (by omega))]
    rfl
  have sig : header pN F (CrestRead.outside n (Profile.slot a R) r 3)=
      phase i j (3+2*pN) (F (3+2*pN)) := by
    rw [header,b,x,y,(hh _ (by omega) (by omega)).mpr (by omega),z,phase,ite_eq_right (show ¬3+2*pN<i by omega),signal,ite_eq_left (show j≤3+2*pN by omega)]
    decide +kernel
  rw [sig] at h1
  refine reject F i j v.il v.ev v.ij v.o ?_ ?_ pN (fun x l u=>bits _ l (by omega))
    (fun x l u=>hh _ l (by omega)) (fun x l u e _=>pp x l u e) h1
  · rw [j' _ (by omega) (by omega),offB.mpr (mt (q _ (by omega)).mp (by omega))];rfl
  · rw [j' _ (by omega) (by omega),onB.mpr ((q _ (by omega)).mpr ⟨v.pinned,by omega⟩)];rfl

#print axioms guard


end Shift
end
end Screen.Coast.Narrow
