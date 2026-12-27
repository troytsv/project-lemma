import CrestPassDawnEdge
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Screen.Coast.Narrow
set_option maxRecDepth 5000
namespace Dawn


theorem bounce (s : Bounds a c k m) (h : Rail a c k P) (d : hs a P%2=0)
    (v : ys a k P%2=1) (z : ¬P (3*a+2)) :
    ∃ j, P (3*a+j) ∧
      (Loss a c off (cut a c P (3*a+j)) ∨
      Odd a c k (cut a c P (3*a+j)) ∧
      (Sunny a k m (cut a c P (3*a+j)) ∨ Night a k m (cut a c P (3*a+j)))) := by
  have :=s.l;have :=s.w;have :=s.offset;have :=s.sum
  have aux (j) (l : 2≤j) (u : j<a) (p : P (3*a+j))
      (f : ys a k (cut a c P (3*a+j))%2=1) : Odd a c k (cut a c P (3*a+j)) := by
    refine ⟨h.trim s (by omega) (by omega) (.inl (by omega)),fun p=>z p.1,?_,f⟩
    rw [dual s p (by omega) u];omega
  by_cases n : Night a k m P
  · obtain ⟨j,q,y,t⟩:=neutral s h d v z
    unfold Active at y
    exact ⟨j,q,.inr ⟨aux j (by omega) (by omega) q t,.inr (fun r=>n r.1)⟩⟩
  have p : P (3*a+(k+m)):=Classical.byContradiction n
  by_cases b : P (4*a+k+m)
  case neg =>
    refine ⟨_,p,.inr ⟨aux _ (by omega) (by omega) p ?_,.inr (fun r=>r.2 (.inl rfl))⟩⟩
    have e : ys a k (cut a c P (3*a+(k+m)))=ys a k P := by
      apply popEq;intro x t u;apply and_iff_left_of_imp;intro q
      have g : x≠4*a+k+m:=by intro z;subst x;exact b q
      unfold D;omega
    rwa [e]
  have f : Full a k m P := fun j l u=>h.link s b (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega)
  obtain ⟨j,l,u,p,_⟩:=edge s h d b z
  have nz : pop (fun x=>P (3*a+x)) 2 m ≠ 0 := by
    have t:=monoPop (l:=2) (fun x=>P (3*a+x)) (show j+1≤m by omega)
    rw [grow _ l,bit1 (P:=fun x=>P (3*a+x)) (x:=j) p] at t;omega
  obtain ⟨i,l,u,q,w⟩:=popMin nz
  have g : Start a m i P:=⟨l,by omega,q,w⟩
  by_cases e : i%2=1
  · obtain ⟨j,p,r,t⟩:=Dawn.next s h d b z f g e
    exact ⟨j,p,.inr ⟨r,.inl t⟩⟩
  obtain ⟨j,p,r⟩:=branch s h d f g (by omega) (by
    intro y q u;apply Nat.le_of_not_gt;intro r
    exact z (h.link s q u (by omega) (by omega) (by omega) (by omega) (by omega))) v
  exact ⟨j,p,.inl r⟩

#print axioms bounce
end Dawn

end
end Screen.DuoPass.FifthHigh
