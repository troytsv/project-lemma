import NorthYRim
namespace Screen.DuoPass.Y
open Interval Current Current.Wide Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t n r u : Nat} {P Q : Board}
set_option maxHeartbeats 1600000
set_option maxRecDepth 4500

theorem north (s : Size a c k m) (e : m%2=0) (w : 3*m≤k+1) : North a c k m := by
  intro i P p t l d
  have :=s.sum;have :=s.offset;have :=s.big;have :=s.odd;have :=p.low
  obtain ⟨r,rk⟩:∃ r, m+(1+2*r)=k := ⟨(k-m)/2,by omega⟩
  obtain ⟨u,b⟩:∃ u, 3+2*u+3=m := ⟨(m-6)/2,by omega⟩
  obtain ⟨v,h⟩:∃ v, mate i v := ⟨i+(1-i%2),by unfold mate;omega⟩
  obtain ⟨g,H,D₀,Q₀⟩:=terrain s e w p l d h
  refine ⟨_,g,H,?_⟩
  let R:=regionY a c k m i t v P
  have ready:Ready a c R:= (p.f.toReady.keep s (by omega : 2*a≤2*a+k+t)).keep s
    (by unfold select;repeat' first | split | omega)
  have stop (x) (j:R x):x≤4*a:=p.stop x j.1.1
  have q:¬R (4*a):=fun j=>j.1.2 (by unfold D;omega)
  have small : Profile.tip a R=right:=by
    simp only [Profile.tip,right,Tip.mk.injEq,onB,offB]
    rw [show 2*a=2*a+0 by omega,show 3*a=3*a+0 by omega]
    exact ⟨(D₀ 0 (by omega)).mpr (by repeat' first | split | omega),
      (Q₀ 0 (by omega)).mpr (by repeat' first | split | omega),q⟩
  unfold mate at h
  have rim:CrestRead.outside m (Profile.slot a R) r 3=if t<m then 13 else 7:=by
    apply outCheck (by omega) rk
    · intro j a₁ a₂
      simp only [Profile.slot,Profile.both,R,Slot.mk.injEq,onB,Q₀ j (by omega),D₀ j (by omega)]
      repeat' first | split | omega
    split <;> simp only [Profile.slot,Profile.both,dark,R,Slot.mk.injEq,onB,offB,Q₀ k (by omega),D₀ k (by omega)]
    all_goals repeat' first | split | omega
  apply (lowerBoard s (CrestWord.certify rk b) ready stop).mp
  rw [calculate,rim,small]
  by_cases l₁:t<m
  · rw [ite_eq_left l₁]
    apply midCheck p.low l (by omega)
    intro j z b₁
    unfold midJ;repeat' split
    all_goals
      simp only [joint,first,pair,Joint.mk.injEq,R,offB,onB,show 2*a+k+j=2*a+(k+j) by omega,
        show 3*a+k+j=3*a+(k+j) by omega,D₀ j (by omega),Q₀ j (by omega),
        D₀ (k+j) (by omega),Q₀ (k+j) (by omega),ite_eq_left l₁]
      omega
  rw [ite_eq_right l₁]
  apply lastCheck p.low (x:=v) h (by omega)
  · intro j z b₁
    unfold lastJ;repeat' split
    all_goals
      simp only [joint,first,pair,behindH,solid,Joint.mk.injEq,R,offB,onB,
        show 2*a+k+j=2*a+(k+j) by omega,show 3*a+k+j=3*a+(k+j) by omega,
        D₀ j (by omega),Q₀ j (by omega),D₀ (k+j) (by omega),Q₀ (k+j) (by omega),ite_eq_right l₁]
      repeat' first | split | omega
  rw [b]
  simp only [joint,R,Joint.mk.injEq,onB,offB,show 2*a+k+m=2*a+(k+m) by omega,
    show 3*a+k+m=3*a+(k+m) by omega,D₀ m (by omega),Q₀ m (by omega),
    D₀ (k+m) (by omega),Q₀ (k+m) (by omega),ite_eq_right l₁]
  repeat' first | split | omega
#print axioms north
end
end Screen.DuoPass.Y
