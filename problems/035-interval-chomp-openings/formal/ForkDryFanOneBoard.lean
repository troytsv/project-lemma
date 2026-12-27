import ForkDryFanOneHead
namespace Screen.DuoPass.FanFifth.DryOne
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y b t g d n z : Nat} {P Q F B : Board}
open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass

theorem space_eq (P:Board) (x:Nat) : space (ink P x)=1 ↔ ¬P x := by
  rw [← offB];cases ink P x <;> decide

theorem board (s:Bounds a c k m) (w:Spec k m g d v t B) (r:Row a k m g d v t B P)
    (f:Ready a c P) (cap:∀ z,P z → z<4*a) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.odd;have :=s.e
  have :=w.r;have :=w.l;have :=w.u;have :=w.p
  obtain ⟨i,eq⟩ : ∃ i, m+(1+2*i)=k := ⟨(k-m)/2,by omega⟩
  obtain ⟨n,e⟩ : ∃ n, 3+2*n+3=m := ⟨(m-6)/2,by omega⟩
  have no (z) (h:g<z) : ¬mark g v t B z := by
    have b:¬B z:=fun b=>by have:=w.b _ b;omega
    simp only [mark,b,false_or];omega
  have few:pop (CrestPass.hole a P) (m+1) (k+1)≤2 := by
    have count (z) (l:m+1≤z) (u:z<k+1) : CrestPass.hole a P z ↔ z=d := by
      rw [CrestPass.hole,r.Q _ (by omega),and_iff_left (no _ (by omega))];omega
    by_cases l:m<d ∧ d≤k
    · rw [popSingle (x:=d) (by omega) (by omega) ((count _ (by omega) (by omega)).mpr rfl)
        (fun z l u=>(count _ l u).mp)];omega
    rw [pop0 (by intro z l u h;have:=(count _ l u).mp h;omega)];omega
  have out:(outside m (Profile.slot a P) i 3,pop (CrestPass.hole a P) (m+1) (k+1))∈rim:=by
    rw [←eq] at few
    rw [←eq,←Nat.zero_add (pop _ _ _)]
    refine runOut i (.head _) (by omega) ?_ (by omega)
    intro j l u
    unfold Profile.slot
    rw [onB.mpr ((r.D _ (by omega)).mpr (by omega))]
    cases ink P (3*a+j) <;> decide
  have b:¬B 0:=fun h=>by have:=w.b _ h;omega
  have h:P (3*a):=(r.Q 0 (by omega)).mpr (by simp only [mark,b,false_or];omega)
  refine (lowerBoard s.toSize (CrestWord.certify eq e) f (fun z h=>by have:=cap _ h;omega)).mp ?_
  have d0:P (2*a):=(r.D 0 (by omega)).mpr (by omega)
  rw [calculate,Profile.tip,onB.mpr d0,onB.mpr h,
    offB.mpr (show ¬P (4*a) by intro l;have:=cap _ l;omega),head s w r e out]
  apply loop w
  · simp only [joint,Joint.mk.injEq]
    refine ⟨offB.mpr (by rw [r.Q _ (by omega)];omega),onB.mpr ((r.D _ (by omega)).mpr (by omega)),
      Bool.eq_iff_iff.mpr ?_,onB.mpr ?_⟩
    · rw [onB,Nat.add_assoc,r.Q _ (by omega),and_iff_left (no _ (by omega)),decide_eq_true_eq]
      unfold pending;split <;> omega
    rw [Nat.add_assoc,r.D _ (by omega)];omega
  intro j l u
  refine ⟨?_,?_,?_⟩
  · unfold joint
    rw [onB.mpr ((r.D _ (by omega)).mpr (by omega):P (2*a+j)),Nat.add_assoc (2*a) k,
      onB.mpr ((r.D _ (by omega)).mpr (by omega):P (2*a+(k+j)))]
    cases ink P (3*a+j) <;> cases ink P (3*a+k+j) <;> decide
  · unfold joint;simp only [space_eq]
    rw [r.Q _ (by omega)];by_cases h:mark g v t B j <;> simp [h] <;> omega
  unfold joint;simp only [space_eq]
  rw [Nat.add_assoc,r.Q _ (by omega),and_iff_left (no _ (by omega))];omega

#print axioms board

end
end Screen.DuoPass.FanFifth.DryOne

