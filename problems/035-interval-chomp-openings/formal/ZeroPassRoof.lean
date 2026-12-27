import ZeroPassNorthCap
import ZeroPassOddLow
namespace Screen.DuoPass.FifthHigh.ZeroRead
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

theorem below (s : Bounds a c k m) (f : Room a c (3*a) P)
    (p : P y) (g : D a c x y) (l : 2*a≤x) : P x := by
  have :=s.l;have :=s.sum;have :=s.offset
  have t := (Gap.physicalD s.toSize.region).mp g
  apply f.ok.2 y p x _ t.1 t.2
  refine ⟨by omega,?_⟩
  rw [←Physical.monoid s.toSize.region.2.1,Interval.member s.toSize.region]
  omega

theorem holdDuo (s : Bounds a c k m) (f : Room a c (3*a) P)
    (u : 3*a≤x) (v : 3*a≤y) : Room a c (3*a) (duo a c P x y) :=
  ⟨(f.toReady.keep s.toSize (show 2*a≤x by omega)).keep s.toSize (by omega),
    fun z l w=>⟨⟨f.haveAt z l w,by unfold D;omega⟩,by unfold D;omega⟩⟩

theorem countEnd (s : Bounds a c k m) (P : Board) :
    pop (CrestPass.hole a P) 1 (a+1)=pop (CrestPass.hole a P) 1 (k+m) +
    bit (CrestPass.hole a P) (k+m) + bit (CrestPass.hole a P) a := by
  have :=s.l;have :=s.sum;have :=s.offset
  have g := grow (CrestPass.hole a P) (by omega : 1≤k+m)
  rw [show k+m+1=a by omega] at g
  rw [grow _ (by omega : 1≤a),g]

theorem parity (s : Bounds a c k m)
    (h : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (same : P (4*a) ↔ P (3*a+(k+m))) :
    pop (CrestPass.hole a P) 1 (k+m)%2=0 := by
  have eq : bit (CrestPass.hole a P) a = bit (CrestPass.hole a P) (k+m) := by
    unfold bit CrestPass.hole
    rw [show 3*a+a=4*a by omega,propext same]
  rw [countEnd s,eq] at h
  omega

theorem lastWith {B : Nat → Prop} (l : x≤m) (p : B x) :
    ∃ L, x≤L ∧ L≤m ∧ B L ∧ ∀ y,L<y → y≤m → ¬B y := by
  induction m with
  | zero => exact ⟨x,by omega,l,p,by intros;omega⟩
  | succ n ih =>
    by_cases b : B (n+1)
    · exact ⟨_,l,by omega,b,by intros;omega⟩
    have u : x≤n := Nat.le_of_not_gt fun z=>b (by rwa [show n+1=x by omega])
    obtain ⟨L,g,t,q,w⟩:=ih u
    refine ⟨L,g,by omega,q,fun y g v=>?_⟩
    by_cases e:y=n+1
    · rwa [e]
    exact w y g (by omega)

theorem roof (s : Bounds a c k m) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : ¬P (3*a+1))
    (mid : ∀ i, m<i → i≤k → P (3*a+i))
    (cap : ∀ x,P x → 4*a<x → 4*a+k<x ∧ x<5*a)
    (h : pop (CrestPass.hole a P) 1 (a+1)%2=0)
    (same : P (4*a) ↔ P (3*a+(k+m)))
    (allH : ∀ t,1≤t → t<m → P (3*a+(k+t)))
    (head : Head a j P) (early : j<m)
    (v : 1≤t) (u : t<m) (p : P (4*a+(k+t))) : ¬goodAt a c off P (3*a-1) := by
  have :=s.w;have :=s.l;have :=s.sum;have :=s.offset
  have e :=parity s h same
  rw [Rim.popAdd _ (j:=m+1) (by omega) (by omega),pop0 (l:=m+1),Nat.add_zero] at e
  · obtain ⟨L,low,up,b,aft⟩:=lastWith (B:=CrestPass.hole a P) (by omega : 1≤m) q1
    have ll : 2≤L := by
      by_cases o : L=1
      · rw [popSingle (x:=1) (by omega) (by omega) q1
          (fun z g d r=>Classical.byContradiction fun w=>aft z (by omega) (by omega) r)] at e
        omega
      omega
    have stop (z) (q : P z) (d : 4*a<z) : 4*a+k+L<z ∧ z≤5*a := by
      have :=cap _ q d
      exact ⟨Nat.lt_of_not_ge fun g=>b (below s f q (by unfold D;omega) (by omega)),by omega⟩
    have :=stop _ p (by omega)
    refine northCap s f q0 q1 allH head early ll (by omega) b ?_ stop e
    intro z g d
    by_cases w : m<z
    · exact mid _ w d
    exact Classical.byContradiction (aft z g (by omega))
  intro z l d b
  by_cases u:z≤k
  · exact b (mid z (by omega) u)
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : k≤z)
  exact b (allH i (by omega) (by omega))

#print axioms roof

end
end Screen.DuoPass.FifthHigh.ZeroRead
