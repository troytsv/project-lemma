import ZeroPassSeal
import CoastPassParity
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

open ZeroRead

theorem strikeFull (s : Screen.Coast.Bounds a c k m) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : ¬P (3*a+1))
    (mid : ∀ j,m<j → j≤k → P (3*a+j))
    (cap : ∀ x,P x → 4*a≤x → 4*a+k<x ∧ x<5*a)
    (h : pop (CrestPass.hole a P) 1 (a+1)%2=1)

    (full : ∀ t,1≤t → t≤m → P (3*a+(k+t)))
    (miss : ∃ z,2≤z ∧ z≤m ∧ ¬P (3*a+z)) : ¬Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  have e : shortfall a P m%2=0 := by
    have d : CrestPass.hole a P a := by
      unfold CrestPass.hole;intro p;have :=cap _ p (by omega);omega
    rw [grow _ (by omega : 1≤a),bit1 d,
      Rim.popAdd _ (j:=m+1) (by omega) (by omega),pop0 (l:=m+1)] at h
    · unfold shortfall;omega
    intro z l u t
    by_cases v:z≤k
    · exact t (mid z (by omega) v)
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : k≤z)
    exact t (full _ (by omega) (by omega))
  obtain ⟨z,l,u,g⟩:=miss
  obtain ⟨L,b,r,d,w⟩:=lastWith (B:=CrestPass.hole a P) u g
  have hi (x) (p : P x) (v : 4*a≤x) : 4*a+k+L<x ∧ x<5*a := by
    have :=cap x p v
    exact ⟨Nat.lt_of_not_ge fun e=>d (ZeroRead.below s f p (by unfold D;omega) (by omega)),by omega⟩
  intro v
  by_cases a₁ : L≤m-2
  · have f₁ : ZeroRead.High a c k m 0 L P :=
      ⟨f.toReady,by omega,q0,q1,by omega,a₁,d,
        fun z l v=>if u:m<z then mid z u v else Classical.byContradiction (w z l (by omega)),
        fun i u=>iff_of_true (f.haveAt _ (by omega) (by omega)) (.inr rfl),
        fun i l u=>iff_of_true (full _ l u) (.inr rfl),hi,e⟩
    exact (Interval.recursion.mp v).2 ⟨_,ZeroRead.shoot s f₁ (j:=0) (by intro;omega)⟩
  let x:=3*a+(k+m)
  have p:=full m (by omega) (by omega)
  have f' : Room a c (3*a) (cut a c P x) :=
    ⟨f.toReady.keep s.toSize (by unfold x;omega),
      fun y l u=>⟨f.haveAt y l u,by unfold x D;omega⟩⟩
  have t:= Narrow.toggle (a:=a) (by omega : 3*a<3*a+(k+m)) (by omega) p c
  refine (Interval.recursion.mp v).2 ⟨x,p,Narrow.bare s f' ⟨q0,by unfold x D;omega⟩ ?_
    (.inr ?_) (by unfold x;omega) ?_⟩
  · intro y p; apply Nat.le_of_not_gt;intro u
    have :=hi _ p.1 (by omega)
    exact p.2 (by unfold x D;omega)
  · refine iff_of_false (fun z=>by have :=cap _ z.1 (by omega);omega)
      (fun z=>z.2 (by unfold x D;omega))
  rw [pop0 (fun y l u d=>d ⟨mid y (by omega) (by omega),by unfold x D;omega⟩)];omega

theorem strike (s : Screen.Coast.Bounds a c k m) (f : Room a c (3*a) P)
    (q0 : P (3*a)) (q1 : ¬P (3*a+1))
    (mid : ∀ j,m<j → j≤k → P (3*a+j))
    (cap : ∀ x,P x → 4*a≤x → 4*a+k<x ∧ x<5*a)
    (h : pop (CrestPass.hole a P) 1 (a+1)%2=1)

    (live : P (4*a+(k+m)))
    (miss : ∃ z,2≤z ∧ z≤m ∧ ¬P (3*a+z)) : ¬Loss a c off P := by
  have :=s.w;have :=s.sum;have :=s.offset;have :=s.l
  exact strikeFull s f q0 q1 mid cap h
    (fun t l u=>ZeroRead.below s f live (by unfold D;omega) (by omega)) miss

#print axioms strike

end
end Screen.DuoPass.FifthHigh
