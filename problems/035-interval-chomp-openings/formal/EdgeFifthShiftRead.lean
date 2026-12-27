import EdgeFifthLineLoss
namespace Screen.DuoPass.EdgeFifth.Solo
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Current.Wide.Arch.CoastPass
noncomputable section
variable {a c k m i j u v l b x y : Nat} {P Q W : Board}
set_option maxHeartbeats 1200000
set_option maxRecDepth 5000

def earlyPairs (n : Nat) := glyphs.flatMap fun a=>
  glyphs.map fun b=>(a,b,(n+weight a+weight b)%2)
def earlyEnd (n : Nat) := [solid,first].flatMap fun a=>
  if weight a%2=n then [(a,behindH,behindH)] else []
def early : Scanner := ⟨[(172,1),(174,1),(175,0),(205,0),(206,1),(211,1),(212,0),
  (214,0),(631,0),(653,1),(660,1),(727,1),(729,0),(790,0)],
  ⟨true,true,true⟩,earlyPairs,earlyEnd,1⟩
theorem advances : running early=true := by decide +kernel
theorem settles : stopping early=true := by decide +kernel

theorem started (x : Joint) (h : x ∈ glyphs) (s : Nat) (v : s=15 ∨ s=16) :
    (openAt first first x s,(1+weight x)%2) ∈ early.bank := by
  simp [glyphs] at h
  rcases h with rfl|rfl|rfl|rfl <;> rcases v with rfl|rfl <;> decide +kernel

theorem earlyRead {t : Nat} (top : joint a k P m=first)
    (prev : joint a k P (m-1)=first) (len : 3+2*b+3=m)
    (v : t=15 ∨ t=16)
    (g : ∀ i, 1≤i → i≤m → joint a k P i ∈ glyphs)
    (p1 : joint a k P 1=behindH) (p2 : joint a k P 2=behindH)
    (p3 : P (3*a+3)) (odd : mass a k P (m-2)%2=1) :
    CrestRead.inside (joint a k P) ⟨true,true,true⟩ b (header b (joint a k P) t)=1 := by
  refine scan (g:=joint a k P) (s:=header b (joint a k P) t) advances settles
    (fun j=>mass a k P j%2) b ?_ ?_ ?_
  · rw [header,len,top,show 3+2*b+2=m-1 by omega,prev]
    have st:=started _ (g (3+2*b+1) (by omega) (by omega)) t v
    rw [show m-2=3+2*b+1 by omega,more _ _ _ (by omega)] at odd
    rw [show mass a k P (3+2*b)%2=(1+weight (joint a k P (3+2*b+1)))%2 by omega]
    exact st
  · intro j l r _
    refine List.mem_flatMap.mpr ⟨_,g j (by omega) (by omega),
      List.mem_map.mpr ⟨_,g (j-1) (by omega) (by omega),?_⟩⟩
    have a1:=more a k P (by omega : 2≤j-2)
    have a2:=more a k P (by omega : 2≤j-1)
    rw [show j-2+1=j-1 by omega] at a1
    rw [show j-1+1=j by omega] at a2
    rw [show (mass a k P j%2+weight (joint a k P j)+weight (joint a k P (j-1)))%2=
      mass a k P (j-2)%2 by omega]
  have e : joint a k P 3 ∈ [solid,first] := by
    have q :=g 3 (by omega) (by omega)
    have u : (joint a k P 3).q=true := onB.mpr p3
    simp [glyphs] at q
    rcases q with q|q|q|q <;> rw [q] at u ⊢ <;> first | decide | contradiction
  have z :=more a k P (by omega : 2≤2)
  have zero : mass a k P 2=0 := by unfold mass;rw [pop0 (by intros;omega),pop0 (by intros;omega)]
  rw [zero,Nat.zero_add] at z
  refine List.mem_flatMap.mpr ⟨_,e,?_⟩
  rw [ite_eq_left (show weight (joint a k P 3)%2=mass a k P 3%2 by rw [z]),p1,p2]
  exact .head _
#print axioms earlyRead
end
end Screen.DuoPass.EdgeFifth.Solo
