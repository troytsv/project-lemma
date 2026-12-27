import FanFifthTile
namespace Screen.DuoPass.FanFifth
open Interval Current.Wide.Arch
noncomputable section
variable {a c r m i j k u v x y : Nat} {P Q : Board}

open Coast
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
def Match (m j t : Nat) :=
  ∃ b, 6≤b ∧ b≤m-2 ∧ b%2=0 ∧
    (j=b-1 ∧ t=b ∨ j=b ∧ t=b ∨ j=b ∧ t=b-1)

variable {t : Nat}

theorem Match.range (d : Match m j t) :
    5≤j ∧ j≤m-2 ∧ 5≤t ∧ t≤m-2 ∧ t≤j+1 := by
  obtain ⟨b,h⟩:=d;omega

set_option linter.unusedSimpArgs false in
theorem tilesBoard (s : Bounds a c k m) (d : Match m j t)
    (f : Room a c (3*a) P) (l:2≤x) (u:x≤3)
    (q : ∀ z, z<a → (P (3*a+z) ↔
      (z≠1 ∧ z≠x ∧ z≠4 ∧ z≠j ∧ z≠k+t ∧ z<k+m-1) ∨ z=k+m-1 ∧ P (4*a)))
    (cap : ∀ z, P z → z≤4*a) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have :=d.range
  have zero:pop (CrestPass.hole a P) (m+1) (k+1)=0:=by
    rw [pop0]
    intro z b w v;exact v ((q _ (by omega)).mpr (by omega))
  refine readBoard s.toSize s.e (by omega) f ((q 0 (by omega)).mpr (by omega)) cap (by omega) ?_
  intro n r eq h _
  rw [zero] at h
  have r₀:r=7:=by simp [rim] at h;omega
  subst r
  let g:=joint a k P
  have get (y) (v:1≤y) (w:y≤m) (z : Joint) (dz:z.d=true) (uz:z.u=true)
      (qz:z.q=true ↔ y≠1 ∧ y≠x ∧ y≠4 ∧ y≠j)
      (hz:z.h=true ↔ (y≠t ∧ y<m-1) ∨ y=m-1 ∧ P (4*a)) : g y=z := by
    unfold g joint
    rw [onB.mpr (f.haveAt _ (by omega) (by omega) : P (2*a+y)),
      onB.mpr (f.haveAt _ (by omega) (by omega) : P (2*a+k+y))]
    cases z
    simp only [Joint.mk.injEq] at *
    refine ⟨?_,dz.symm,?_,uz.symm⟩
    · apply Bool.eq_iff_iff.mpr;rw [onB,q _ (by omega),qz];omega
    apply Bool.eq_iff_iff.mpr;rw [onB,Nat.add_assoc,q _ (by omega),hz]
    by_cases h:P (4*a) <;> simp [h] <;> omega
  have f₀:g m=first:=get _ (by omega) (by omega) _ rfl rfl (by simp [first];omega)
    (by simp [first];omega)
  have f₁:g (m-1)=(if ink P (4*a) then solid else first):=by
    cases y:ink P (4*a)
    · have :=offB.mp y
      exact get _ (by omega) (by omega) first rfl rfl (by simp [first];omega)
        (by simp [first,this])
    have :=onB.mp y
    exact get _ (by omega) (by omega) solid rfl rfl (by simp [solid];omega)
      (by simp [solid,this])
  have read (y) (v:1≤y) (w:y<m-1) (z:Joint) (dz:z.d=true) (uz:z.u=true)
      (qz:z.q=true ↔ y≠1 ∧ y≠x ∧ y≠4 ∧ y≠j) (hz:z.h=true ↔ y≠t) : g y=z :=
    get y v (by omega) z dz uz qz (by rw [hz];omega)
  have one:g 1=behindH := read _ (by omega) (by omega) _ rfl rfl (by simp [behindH])
    (by simp [behindH];omega)
  have four:g 4=behindH := read _ (by omega) (by omega) _ rfl rfl (by simp [behindH])
    (by simp [behindH];omega)
  have lo:g x=behindH := read _ (by omega) (by omega) _ rfl rfl (by simp [behindH])
    (by simp [behindH];omega)
  have exactS (z) (v:2≤z) (w:z<m-1) (r:z≠4) (e:z≠x) (p:z≠j) (o:z≠t) : g z=solid :=
    read _ (by omega) w _ rfl rfl (by simp [solid];omega) (by simp [solid];omega)
  have bottom₀:(g 3,g 2)∈bottom:=by
    by_cases e:x=2
    · subst x;rw [lo,exactS _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)];decide
    have e:x=3:=by omega
    subst x;rw [lo,exactS _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega)];decide
  cases n with
  | zero => omega
  | succ n =>
    rw [header,eq,show 3+2*(n+1)+2=m-1 by omega]
    change CrestRead.inside g _ _ (openAt (g m) (g (m-1)) _ _)=1
    rw [f₀,f₁]
    obtain ⟨b,y₁,y₂,o,p⟩:=d
    refine tilesRun (t:=b) _ true one bottom₀ four y₁ o (by omega) ?_
      (fun i l h z₁ z₂=>exactS _ (by omega) (by omega) (by omega) (by omega) (by omega) (by omega))
    rcases p with ⟨rfl,rfl⟩|⟨rfl,rfl⟩|⟨rfl,rfl⟩
    all_goals
      simp only [tiles,List.mem_cons,List.not_mem_nil,or_false,Prod.mk.injEq]
      first
      | left;constructor <;> apply read <;> (first | rfl | simp [first,behindH] <;> omega | omega)
      | right;left;constructor <;> apply read <;> (first | rfl | simp [pair,solid] <;> omega | omega)
      | right;right;constructor <;> apply read <;> (first | rfl | simp [first,behindH] <;> omega | omega)

#print axioms tilesBoard
end
end Screen.DuoPass.FanFifth
