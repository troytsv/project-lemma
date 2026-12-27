import CrossPick
namespace Screen.Coast.Narrow.Shore
open Interval Layers Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
open Screen.Coast Screen.Coast.Narrow
noncomputable section
variable {a c k n m i j r x y z t b s u v : Nat} {P Q W : Board}
set_option maxHeartbeats 3800000
set_option maxRecDepth 5000

theorem Lower.select (s : Bounds a c k n) (h : Lower a c P) (safe : Quiet a c P)
    (o : pop P (4*a+2) (5*a+1)%2=1) : ∃ x,4*a<x ∧ P x ∧ Quiet a c (cut a c P x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  obtain ⟨x,l,u,p,e,t⟩:=edgePick s P o
  have g:=h.shed s (by omega : 4*a<x)
  refine ⟨x,by omega,p,?_⟩
  intro y v
  by_cases lo : y≤3*a+1
  · exact g.low s y lo
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤y)
  by_cases hi : n<j
  · by_cases mid : j≤k+2
    · exact g.lowExit s hi mid
    exact (g.push s (by omega : k+2<j) (by omega) (by omega : n<n+1) (by omega) e).reject
  rcases t j (by omega) (by omega) with d|d|d
  · have eq : cut a c (cut a c P x) (3*a+j) = cut a c P (3*a+j) := by
      funext z; apply propext
      exact ⟨fun q=>⟨q.1.1,q.2⟩,fun q=>⟨⟨q.1,fun v=>q.2 (by unfold D at *;omega)⟩,q.2⟩⟩
    rintro ⟨q,r⟩
    rw [eq] at r
    exact safe _ v ⟨q.1,r⟩
  · exact (g.pass s (by omega) (by omega) (by omega : n<n+1) (by omega) (.inl rfl) d).reject
  exact g.fromRight s (by omega) (by omega) d

theorem Lower.balance (s : Bounds a c k n) (h : Lower a c P) :
    Loss a c off P ↔ Quiet a c P ∧ pop P (4*a+2) (5*a+1)%2=0 := by
  induction w : pop P (4*a+2) (5*a+1) using Nat.strongRecOn generalizing P with
  | ind t ih =>
    have step (x) (l : 4*a<x) (p : P x) :
        Loss a c off (cut a c P x) ↔ Quiet a c (cut a c P x) ∧ t%2=1 := by
      have :=h.cap _ p
      have d:=thin p (by omega : 4*a+2≤x) (by omega) c
      rw [ih _ (show pop (cut a c P x) (4*a+2) (5*a+1)<t by omega) (h.shed s l) rfl]
      exact and_congr_right fun _=>by omega
    constructor
    · intro r
      have safe : Quiet a c P := fun x _ g=>(recursion.mp r).2 ⟨x,g⟩
      refine ⟨safe,?_⟩
      apply Classical.byContradiction;intro b
      obtain ⟨x,l,p,q⟩:=h.select s safe (by omega)
      exact (recursion.mp r).2 ⟨x,p,(step x l p).mpr ⟨q,by omega⟩⟩
    rintro ⟨safe,b⟩
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,q⟩
    by_cases l : x≤4*a
    · exact safe x l ⟨p,q⟩
    have := ((step x (by omega) p).mp q).2
    omega

#print axioms Lower.balance

end
end Screen.Coast.Narrow.Shore
