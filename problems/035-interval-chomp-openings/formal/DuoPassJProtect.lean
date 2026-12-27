import DuoPassJBackway
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

def BackGuard (a c m : Nat) :=
  ∀ {P}, Room a c (3*a) P → ∀ j t, 3≤j → j+3≤m → j%2=1 → t%2=0 → 2≤t → t<j →
    (∀ z, z≤t → P (3*a+z)) →
    (∀ z, 3≤z → z<j → z%2=1 → (P (3*a+z) ↔ P (3*a+z+1))) →
    (∀ z, j≤z → z<a → (P (3*a+z) ↔ z≠j ∧ z≠m-1 ∧ z≠a-1)) →
    (∀ z, P (4*a+z) ↔ z≤t ∧ z≠2) → ¬goodAt a c off P (3*a+1)

def signal (j z : Nat) (p : Joint) := if j≤z then 177 else if p=solid then 730 else 692

theorem rejectB (f : Nat → Joint) (j : Nat) (_l : 3≤j) (o : j%2=1)
    (b : f 1=behindH) (a : f 2=solid) (r : Nat)
    (w : ∀ y, 3≤y → y≤3+2*r → f y=solid ∨ f y=behindH)
    (h : ∀ y, j≤y → y≤3+2*r → (f y=solid ↔ y≠j))
    (d : ∀ y, 3≤y → y<j → y%2=1 → y<3+2*r → f y=f (y+1)) :
    CrestRead.inside f ⟨true,true,true⟩ r (signal j (3+2*r) (f (3+2*r)))≠1 := by
  induction r with
  | zero =>
    rw [CrestRead.inside,a,b]
    unfold signal
    split
    · rcases w 3 (by omega) (by omega) with s|s <;> rw [s] <;> decide +kernel
    rcases w 3 (by omega) (by omega) with s|s <;> rw [s] <;> decide +kernel
  | succ r ih =>
    let x:=3+2*r
    have z : x=3+2*r := rfl
    rw [CrestRead.inside]
    change CrestRead.inside f ⟨true,true,true⟩ r
      (stride (f (x+2)) (f (x+1)) (signal j (x+2) (f (x+2)))) ≠ 1
    have step : stride (f (x+2)) (f (x+1)) (signal j (x+2) (f (x+2))) =
        signal j x (f x) := by
      unfold signal
      by_cases e : j≤x
      · rw [ite_eq_left e,ite_eq_left (show j≤x+2 by omega),
          (h _ (by omega) (by omega)).mpr (by omega),(h _ (by omega) (by omega)).mpr (by omega)]
        decide +kernel
      rw [ite_eq_right e,d x (by omega) (by omega) (by omega) (by omega)]
      by_cases t : j≤x+2
      · rw [ite_eq_left t,(w (x+2) (by omega) (by omega)).resolve_left
          (fun p=>(h _ t (by omega)).mp p (by omega))]
        rcases w (x+1) (by omega) (by omega) with s|s <;> rw [s] <;> decide +kernel
      rw [ite_eq_right t]
      rcases w (x+2) (by omega) (by omega) with s|s <;>
        rcases w (x+1) (by omega) (by omega) with p|p <;> rw [s,p] <;> decide +kernel
    rw [step]
    exact ih (fun y p b=>w y p (by omega)) (fun y p b=>h y p (by omega))
      (fun y p a o b=>d y p a o (by omega))

theorem backGuard (s : Bounds a c k m) : BackGuard a c m := by
  intro P f j t l u o _ tl _ low pair high top h
  have :=s.sum;have :=s.offset;have :=s.e;have :=s.w;have :=s.l;have :=s.odd
  let R := cut a c P (3*a+1)
  have g : Room a c (3*a) R :=
    ⟨f.toReady.keep s.toSize (by omega),fun _ v t=>⟨f.haveAt _ v t,by unfold D;omega⟩⟩
  have cap : ∀ z, R z → z≤4*a := by
    intro z p
    by_cases x : z≤4*a
    · omega
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 4*a≤z by omega)
    have :=(top i).mp p.1;have :=p.2;unfold D at this;omega
  have q (z) (v : z<a) : R (3*a+z) ↔ P (3*a+z) ∧ z≠1 := by
    unfold R cut;apply and_congr_right;intro;unfold D;omega
  have eq (z) (h : j≤z) (v : z<a) : R (3*a+z) ↔ z≠j ∧ z≠m-1 ∧ z≠a-1 := by
    rw [q _ v,high _ h v];omega
  have m' : pop (CrestPass.hole a R) (m+1) (k+1)=0 := by
    apply pop0;intro z h v d;unfold CrestPass.hole at d;rw [eq _ (by omega) (by omega)] at d;omega
  obtain ⟨r,eq'⟩ : ∃ r, m+(1+2*r)=k := ⟨(k-m)/2,by omega⟩
  obtain ⟨n,b⟩ : ∃ n, 3+2*n+3=m := ⟨(m-6)/2,by omega⟩
  have z : (CrestRead.outside m (Profile.slot a R) r 3,0) ∈ rim := by
    rw [←m',←eq',←Nat.zero_add (pop _ _ _)]
    rw [←eq'] at m'
    refine runOut r (.head _) (by omega) ?_ (by omega)
    intro i t v;unfold Profile.slot
    rw [onB.mpr (g.haveAt (2*a+i) (by omega) (by omega))]
    cases ink R (3*a+i) <;> decide
  simp [rim] at z
  have h1 := (lowerBoard s.toSize (CrestWord.certify eq' b) g.toReady cap).mpr h.2
  have q0 : R (3*a) := (q 0 (by omega)).mpr ⟨low 0 (by omega),by omega⟩
  have top' : R (4*a) := ⟨(top 0).mpr (by omega),by unfold D;omega⟩
  rw [calculate,Profile.tip,onB.mpr (g.haveAt (2*a) (by omega) (by omega)),onB.mpr q0,onB.mpr top'] at h1
  let F := joint a k R
  have j' (x) (l : 1≤x) (r : x<m) : F x=⟨ink R (3*a+x),true,true,true⟩ := by
    unfold F joint
    rw [onB.mpr (g.haveAt (2*a+x) (by omega) (by omega)),
      onB.mpr (g.haveAt (2*a+k+x) (by omega) (by omega)),Nat.add_assoc (3*a),
      onB.mpr ((eq (k+x) (by omega) (by omega)).mpr (by omega))]
  have bits (x) (l : 3≤x) (b : x<m) : F x=solid ∨ F x=behindH := by
    rw [j' _ (by omega) b];cases ink R (3*a+x) <;> decide
  have hh (x) (g : j≤x) (b : x+2≤m) : F x=solid ↔ x≠j := by
    rw [j' _ (by omega) (by omega)];simp only [solid,Joint.mk.injEq,onB,and_true,eq _ g (by omega)];omega
  have pp (x) (v : 3≤x) (g : x<j) (e : x%2=1) : F x=F (x+1) := by
    rw [j' _ (by omega) (by omega),j' _ (by omega) (by omega)]
    have w :=pair _ v g e
    rw [Nat.add_assoc] at w
    have p : R (3*a+x) ↔ R (3*a+(x+1)) := by rw [q _ (by omega),q _ (by omega),w];apply and_congr_right;intro;omega
    unfold ink;rw [propext p]

  have x : F m=first := by
    unfold F joint
    rw [onB.mpr (g.haveAt (2*a+m) (by omega) (by omega)),
      onB.mpr (g.haveAt (2*a+k+m) (by omega) (by omega)),Nat.add_assoc (3*a) k,
      onB.mpr ((eq m (by omega) (by omega)).mpr (by omega)),
      offB.mpr (mt (eq (k+m) (by omega) (by omega)).mp (by omega))]
    rfl
  have y : F (3+2*n+2)=behindH := by
    rw [j' _ (by omega) (by omega),offB.mpr (mt (eq _ (by omega) (by omega)).mp (by omega))]
    rfl
  have sig : header n F (CrestRead.outside m (Profile.slot a R) r 3)=
      signal j (3+2*n) (F (3+2*n)) := by
    rw [header,b,x,y,(hh _ (by omega) (by omega)).mpr (by omega),z,signal,ite_eq_left (show j≤3+2*n by omega)]
    decide +kernel
  rw [sig] at h1
  refine rejectB F j l o ?_ ?_ n (fun x l u=>bits _ l (by omega))
    (fun x l u=>hh _ l (by omega)) (fun x l u e _=>pp x l u e) h1
  · rw [j' _ (by omega) (by omega),offB.mpr (mt (q _ (by omega)).mp (by omega))];rfl
  · rw [j' _ (by omega) (by omega),onB.mpr ((q _ (by omega)).mpr ⟨low _ tl,by omega⟩)];rfl

#print axioms backGuard

end
end Screen.DuoPass.Y.Jump

