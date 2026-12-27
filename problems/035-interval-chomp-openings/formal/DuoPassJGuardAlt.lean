import DuoPassJRunAlt
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

theorem mixedGuard (s : Bounds a c k m) (f : Room a c (3*a) P)
    (il : 4≤i) (ij : i<j) (ev : i%2=0) (u : j<m) (o : j%2=1)
    (q0 : P (3*a)) (point : P (3*a+i))
    (pair : ∀ z, 2≤z → z<j → (z<i ∧ z%2=0 ∨ i<z ∧ z%2=1) → (P (3*a+z) ↔ P (3*a+z+1)))
    (high : ∀ z, j≤z → z<a → (P (3*a+z) ↔ z≠j ∧ z≠m+1))
    (top : ∀ z, P (4*a+z) → 1≤z ∧ z≤m) : ¬goodAt a c off P (3*a+1) := by
  intro h
  have :=s.sum;have :=s.offset;have :=s.e;have :=s.w;have :=s.l;have :=s.odd
  let R := cut a c P (3*a+1)
  have g : Room a c (3*a) R :=
    ⟨f.toReady.keep s.toSize (by omega),fun _ v t=>⟨f.haveAt _ v t,by unfold D;omega⟩⟩
  have cap : ∀ z, R z → z≤4*a := by
    intro z p
    by_cases x : z<4*a
    · omega
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 4*a≤z by omega)
    have :=top i p.1;have :=p.2;unfold D at this;omega
  have q (z) (v : z<a) : R (3*a+z) ↔ P (3*a+z) ∧ z≠1 := by
    unfold R cut;apply and_congr_right;intro;unfold D;omega
  have eq (z) (h : j≤z) (v : z<a) : R (3*a+z) ↔ z≠j ∧ z≠m+1 := by
    rw [q _ v,high _ h v];omega
  have m' : pop (CrestPass.hole a R) (m+1) (k+1)=1 := by
    have b : CrestPass.hole a R (m+1) := by unfold CrestPass.hole;rw [eq _ (by omega) (by omega)];omega
    apply popSingle (by omega) (by omega) b
    intro z h v d;unfold CrestPass.hole at d;rw [eq _ (by omega) (by omega)] at d;omega
  obtain ⟨r,eq'⟩ : ∃ r, m+(1+2*r)=k := ⟨(k-m)/2,by omega⟩
  obtain ⟨n,b⟩ : ∃ n, 3+2*n+3=m := ⟨(m-6)/2,by omega⟩
  have z : (CrestRead.outside m (Profile.slot a R) r 3,1) ∈ rim := by
    rw [←m',←eq',←Nat.zero_add (pop _ _ _)]
    rw [←eq'] at m'
    refine runOut r (.head _) (by omega) ?_ (by omega)
    intro i t v;unfold Profile.slot
    rw [onB.mpr (g.haveAt (2*a+i) (by omega) (by omega))]
    cases ink R (3*a+i) <;> decide
  simp [rim] at z
  have h1 := (lowerBoard s.toSize (CrestWord.certify eq' b) g.toReady cap).mpr h.2
  have q0 : R (3*a) := (q 0 (by omega)).mpr ⟨q0,by omega⟩
  have top' : ¬R (4*a) := fun d=>by have :=top 0 d.1;omega
  rw [calculate,Profile.tip,onB.mpr (g.haveAt (2*a) (by omega) (by omega)),onB.mpr q0,offB.mpr top'] at h1
  let F := joint a k R
  have j' (x) (l : 1≤x) (r : x≤m) : F x=⟨ink R (3*a+x),true,true,true⟩ := by
    unfold F joint
    rw [onB.mpr (g.haveAt (2*a+x) (by omega) (by omega)),
      onB.mpr (g.haveAt (2*a+k+x) (by omega) (by omega)),Nat.add_assoc (3*a),
      onB.mpr ((eq (k+x) (by omega) (by omega)).mpr (by omega))]
  have bits (x) (l : 2≤x) (b : x≤m) : F x=solid ∨ F x=behindH := by
    rw [j' _ (by omega) b];cases ink R (3*a+x) <;> decide
  have hh (x) (g : j≤x) (b : x≤m) : F x=solid ↔ x≠j := by
    rw [j' _ (by omega) b];simp only [solid,Joint.mk.injEq,onB,and_true,eq _ g (by omega)];omega
  have pp (x) (v : 2≤x) (g : x<j) (e : x<i ∧ x%2=0 ∨ i<x ∧ x%2=1) : F x=F (x+1) := by
    rw [j' _ (by omega) (by omega),j' _ (by omega) (by omega)]
    have w :=pair _ v g e
    rw [Nat.add_assoc] at w
    have p : R (3*a+x) ↔ R (3*a+(x+1)) := by rw [q _ (by omega),q _ (by omega),w];apply and_congr_right;intro;omega
    unfold ink;rw [propext p]
  refine rejectMixed F i j il ev ij o ?_ ?_ n _ (fun x l u=>bits _ l (by omega))
    (fun x l u=>hh _ l (by omega)) (fun x l u e _=>pp x (by omega) u (Or.inr ⟨l,e⟩))
    (fun x l u e _=>pp x l (by omega) (Or.inl ⟨u,e⟩)) ?_ h1
  · rw [j' _ (by omega) (by omega),offB.mpr (mt (q _ (by omega)).mp (by omega))];rfl
  · rw [j' _ (by omega) (by omega),onB.mpr ((q _ (by omega)).mpr ⟨point,by omega⟩)];rfl
  change if 3+2*n<i then header n F (CrestRead.outside m (Profile.slot a R) r 3)∈residual else flows j (3+2*n) (F (3+2*n)) (header n F (CrestRead.outside m (Profile.slot a R) r 3))
  rw [header,b,(hh m (by omega) (by omega)).mpr (by omega)]
  by_cases y : j=3+2*n+2
  · have a2 := (bits j (by omega) (by omega)).resolve_left (fun d=> (hh _ (by omega) (by omega)).mp d rfl)
    rw [←y,a2]
    rcases bits (3+2*n+1) (by omega) (by omega) with t|t
    · rw [t,show openAt solid behindH solid (CrestRead.outside m (Profile.slot a R) r 3)=200 by
        rcases z with z|z <;> rw [z] <;> decide +kernel]
      split;exact (by decide);exact ⟨by decide,by omega,by omega,by omega⟩
    rw [t,show openAt solid behindH behindH (CrestRead.outside m (Profile.slot a R) r 3)=198 by
      rcases z with z|z <;> rw [z] <;> decide +kernel]
    have g : i<3+2*n := by
      have d : P (3*a+(3+2*n+1)) → False := by
        intro p;rw [j' _ (by omega) (by omega),onB.mpr ((q _ (by omega)).mpr ⟨p,by omega⟩)] at t;contradiction
      have ne : i≠3+2*n+1 := fun h=>d (h ▸ point)
      omega
    rw [ite_eq_right (by omega)]
    exact ⟨by decide,by omega,fun _=>by rw [pp _ (by omega) (by omega) (by omega),t],by omega⟩
  rw [(hh (3+2*n+2) (by omega) (by omega)).mpr (by omega),(hh (3+2*n+1) (by omega) (by omega)).mpr (by omega),
    show openAt solid solid solid (CrestRead.outside m (Profile.slot a R) r 3)=216 by
      rcases z with z|z <;> rw [z] <;> decide +kernel]
  rw [ite_eq_right (by omega)]
  exact ⟨by decide,by omega,by omega,by omega⟩

#print axioms mixedGuard

end
end Screen.DuoPass.Y.Jump

