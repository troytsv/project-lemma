import ForkDryFanRun
namespace Screen.DuoPass.FanFifth.WideSplit
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y b t : Nat} {P Q F : Board}
open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass

set_option linter.unusedSimpArgs false in
theorem readBare (s : Bounds a c k m) (f:Room a c (3*a) P)
    (l:4≤b) (h:b≤m-2) (e:b%2=0) (d:t=b ∧ (F b ∨ F (b-1)) ∨ t=b-1 ∧ F b)
    (bounds:∀ z,F z → 2≤z ∧ z≤b) (odd:pop F 2 (b+1)%2=1)
    (q : ∀ z,z<a → (P (3*a+z) ↔ z≠1 ∧ ¬F z ∧
       ((z≠k+t ∧ z<k+m-1) ∨ z=k+m-1 ∧ P (4*a))))
    (cap : ∀ z, P z → z≤4*a) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have tr:t=b ∨ t=b-1:=d.imp And.left And.left
  have notHigh (z) (v:b<z):¬F z:=fun h=>by have :=bounds _ h;omega
  have zero:pop (CrestPass.hole a P) (m+1) (k+1)=0:=by
    rw [pop0]
    intro z b w v;exact v ((q _ (by omega)).mpr ⟨by omega,fun h=>by have:=bounds _ h;omega,by omega⟩)
  refine readBoard s.toSize s.e (by omega) f ((q 0 (by omega)).mpr ⟨by omega,fun h=>by have:=bounds _ h;omega,by omega⟩) cap (by omega) ?_
  intro n r eq h _
  rw [zero] at h
  have r₀:r=7:=by simp [rim] at h;omega
  subst r
  let g:=joint a k P
  have get (y) (v:1≤y) (w:y≤m) (z : Joint) (dz:z.d=true) (uz:z.u=true)
      (qz:z.q=true ↔ y≠1 ∧ ¬F y)
      (hz:z.h=true ↔ (y≠t ∧ y<m-1) ∨ y=m-1 ∧ P (4*a)) : g y=z := by
    unfold g joint
    rw [onB.mpr (f.haveAt _ (by omega) (by omega) : P (2*a+y)),
      onB.mpr (f.haveAt _ (by omega) (by omega) : P (2*a+k+y))]
    cases z
    simp only [Joint.mk.injEq] at *
    refine ⟨?_,dz.symm,?_,uz.symm⟩
    · apply Bool.eq_iff_iff.mpr;rw [onB,q _ (by omega),qz];by_cases e:F y <;> simp [e] <;> omega
    apply Bool.eq_iff_iff.mpr;rw [onB,Nat.add_assoc,q _ (by omega),hz]
    have no: ¬ F (k+y):=fun h=>by have:=bounds _ h;omega
    by_cases h:P (4*a) <;> simp [h,no] <;> omega
  have f₀:g m=first:=get _ (by omega) (by omega) _ rfl rfl (by simp [first,notHigh m (by omega)];omega)
    (by simp [first];omega)
  have f₁:g (m-1)=(if ink P (4*a) then solid else first):=by
    cases y:ink P (4*a)
    · have :=offB.mp y
      exact get _ (by omega) (by omega) first rfl rfl (by simp [first,notHigh (m-1) (by omega)];omega)
        (by simp [first,this])
    have :=onB.mp y
    exact get _ (by omega) (by omega) solid rfl rfl (by simp [solid,notHigh (m-1) (by omega)];omega)
      (by simp [solid,this])
  have read (y) (v:1≤y) (w:y<m-1) (z:Joint) (dz:z.d=true) (uz:z.u=true)
      (qz:z.q=true ↔ y≠1 ∧ ¬F y) (hz:z.h=true ↔ y≠t) : g y=z :=
    get y v (by omega) z dz uz qz (by rw [hz];omega)
  have one:g 1=behindH := read _ (by omega) (by omega) _ rfl rfl (by simp [behindH])
    (by simp [behindH];omega)
  have below (z) (v:2≤z) (w:z<m-1) (ne:z≠t) : g z∈ordinary ∧ miss (g z)=bit F z := by
    by_cases y:F z
    · have h:g z=behindH:=read _ (by omega) w _ rfl rfl (by simp [behindH,y]) (by simp [behindH,ne])
      rw [h,bit1 y];decide
    have h:g z=solid:=read _ (by omega) w _ rfl rfl (by simp [solid,y];omega) (by simp [solid,ne])
    rw [h,bit0 y];decide
  have hit (z) (v:2≤z) (w:z<m-1) (y:F z) (ne:z≠t) : g z=behindH :=
    read _ (by omega) w _ rfl rfl (by simp [behindH,y]) (by simp [behindH,ne])
  have ok (z) (v:2≤z) (w:z<m-1) (y:¬F z) (ne:z≠t) : g z=solid :=
    read _ (by omega) w _ rfl rfl (by simp [solid,y];omega) (by simp [solid,ne])
  have both (y:F t) : g t=pair :=
    read _ (by omega) (by omega) _ rfl rfl (by simp [pair,y]) (by simp [pair])
  have only (y:¬F t) : g t=first :=
    read _ (by omega) (by omega) _ rfl rfl (by simp [first,y];omega) (by simp [first])
  have gap (z) (v:2≤z) (w:z<m-1):miss (g z)=bit F z := by
    by_cases eq:z=t
    · subst z
      by_cases y:F t
      · rw [both y,bit1 y];rfl
      rw [only y,bit0 y];rfl
    exact (below z v w eq).2
  have sp:(g b,g (b-1))∈special:=by
    rcases d with ⟨rfl,y⟩|⟨dt,y⟩
    · by_cases r:F t
      · rw [both r]
        by_cases f:F (t-1)
        · rw [hit _ (by omega) (by omega) f (by omega)];decide
        rw [ok _ (by omega) (by omega) f (by omega)];decide
      rw [only r,hit _ (by omega) (by omega) (y.resolve_left r) (by omega)];decide
    rw [hit _ (by omega) (by omega) y (by omega),← dt]
    by_cases z:F t
    · rw [both z];decide
    rw [only z];decide
  rw [header,eq,show 3+2*n+2=m-1 by omega]
  change CrestRead.inside g _ _ (openAt (g m) (g (m-1)) _ _)=1
  rw [f₀,f₁]
  exact run _ true one l e (by omega) sp odd (gap _ (by omega) (by omega)) (gap _ (by omega) (by omega))
    (fun z v w=>below z v (by omega) (by omega)) (fun z v w=>ok z (by omega) (by omega) (notHigh z v) (by omega))

#print axioms readBare

end
end Screen.DuoPass.FanFifth.WideSplit

