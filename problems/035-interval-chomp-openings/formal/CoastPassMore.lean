import CoastPassBare
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000

def walk := [(3,0),(12,0),(18,0),(10,1),(11,1)]

def enters (s d : Nat) := ∃ b, (s,b) ∈ rim ∧ d%2=b%2

theorem throughCenter (r : Nat) (h : (s,x%2) ∈ walk)
    (v : s=3 → ∃ j, n<j ∧ j≤n+(1+2*r) ∧ P (3*a+j))
    (f : ∀ j, n<j → j≤n+(1+2*r) → Profile.slot a P j ∈ slots) :
    enters (outside n (Profile.slot a P) r s) (x+pop (CrestPass.hole a P) (n+1) (n+(1+2*r)+1)) := by
  induction r generalizing s x with
  | zero =>
    have check : (walk.all fun p=>slots.all fun u=>
        if p.1=3 ∧ u.q=false then true else
        rim.any fun b=>decide (b.1=beginAt u p.1 ∧ b.2%2=(p.2+space u.q)%2))=true := by decide +kernel
    have w : ¬(s=3 ∧ (Profile.slot a P (n+1)).q=false) := by
      rintro ⟨m,d⟩;obtain ⟨j,l,u,p⟩:=v m
      rw [show j=n+1 by omega] at p;exact (offB.mp d) p
    have c:=List.all_eq_true.mp (List.all_eq_true.mp check _ h) _ (f (n+1) (by omega) (by omega))
    rw [ite_eq_right w] at c
    obtain ⟨⟨b,m⟩,r,h'⟩:=List.any_eq_true.mp c
    obtain ⟨e,d⟩:=of_decide_eq_true h'
    change b=beginAt (Profile.slot a P (n+1)) s at e
    rw [outside,show n+(1+2*0)+1=n+1+1 by omega,grow _ (by omega),
        pop0 (by intro y u v;omega),Nat.zero_add]
    refine ⟨m,by rw [←e];exact r,?_⟩
    simp only [Profile.slot,spaceInk] at d
    omega
  | succ r ih =>
    let u := Profile.slot a P (n+(1+2*r+2))
    let v' := Profile.slot a P (n+(1+2*r+1))
    have check : (walk.all fun p=>slots.all fun u=>slots.all fun v=>
        decide ((shrink u v p.1,(p.2+space u.q+space v.q)%2) ∈ walk ∧
          (shrink u v p.1=3 → p.1=3 ∧ u.q=false ∧ v.q=false)))=true := by decide +kernel
    have d:=of_decide_eq_true (List.all_eq_true.mp (List.all_eq_true.mp
      (List.all_eq_true.mp check _ h) _ (f _ (by omega : n<n+(1+2*r+2)) (by omega))) _
        (f _ (by omega : n<n+(1+2*r+1)) (by omega)))
    rw [outside]
    have m : (shrink u v' s,(x+space u.q+space v'.q)%2) ∈ walk := by
      rw [show (x+space u.q+space v'.q)%2=(x%2+space u.q+space v'.q)%2 by omega]
      exact d.1
    have y : shrink u v' s=3 → ∃ j, n<j ∧ j≤n+(1+2*r) ∧ P (3*a+j) := by
      intro l
      obtain ⟨w,e₁,e₂⟩:=d.2 l
      obtain ⟨j,t,o,p⟩:=v w
      have l₁ : j≠n+(1+2*r+2) := fun b=>offB.mp e₁ (by rwa [←b])
      have l₂ : j≠n+(1+2*r+1) := fun b=>offB.mp e₂ (by rwa [←b])
      exact ⟨j,t,by omega,p⟩
    have c:=ih m y (fun j l b=>f j l (by omega))
    rw [show n+(1+2*(r+1))+1=n+(1+2*r)+1+1+1 by omega,grow _ (by omega),grow _ (by omega)]
    unfold u v' Profile.slot at c
    simp only [spaceInk,←Nat.add_assoc n (1+2*r)] at c
    rw [show x+(pop (CrestPass.hole a P) (n+1) (n+(1+2*r)+1)+
        bit (CrestPass.hole a P) (n+(1+2*r)+1)+bit (CrestPass.hole a P) (n+(1+2*r)+1+1))=
        x+bit (CrestPass.hole a P) (n+(1+2*r)+1+1)+bit (CrestPass.hole a P) (n+(1+2*r)+1)+
        pop (CrestPass.hole a P) (n+1) (n+(1+2*r)+1) by omega]
    exact c

#print axioms throughCenter
end
end Screen.Coast.Narrow
