import ArchSpanStroke
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

theorem narrow (s : Data a c k n) (h : Ready a c P) (t : First a k P i)
    (p : v a k P%2=i%2) :
    ∃ x, i<x ∧ x<hi a ∧ P x ∧ w a k (cut a c P x)=1 := by
  have :=t.low
  obtain ⟨x,l,g,b,d⟩:=t.next s.toSize h p
  obtain ⟨_,_,q,_⟩:=takeV s.toSize (by omega : lo a k≤x) (by omega) b
  have y:=t.remains s.toSize l (by omega) b
  refine ⟨x,l,g,b,popSingle (by omega : lo a k+a≤i+a) (by have :=t.high;omega : i+a<hi a+a) y.on ?_⟩
  intro z r w p
  have j:=(q (z-a) (by omega) (by omega)).mp (by rw [Nat.sub_add_cancel (by omega)];exact p)
  by_cases e:z-a<i
  · exact False.elim (t.left _ (by omega) e j.1)
  by_cases e:i<z-a
  · exact False.elim (d _ e j.2 (prior s.toSize h j.1 (by omega) (Nat.le_refl _) (by omega)))
  omega

theorem reach (s : Data a c k n) (h : Bare a c k P) (q : ¬key a k P) (e : ¬base a k P) :
    moveTo a c k P (base a k) := by
  have :=s.ranges
  have z:¬P (hi a+a):=fun p=>Nat.lt_irrefl _ (h.bound _ p)
  by_cases u:mid a k P%2=0
  · by_cases l:left a k P%2=1
    · by_cases p:P (hi a)
      · by_cases y:w a k P%2=0
        · obtain ⟨g,y'⟩:=lowerStroke s (by omega) (Nat.le_refl _) p
          have :=topV s.toSize p
          exact ⟨_,by omega,p,.inl ⟨by omega,by omega,by omega⟩⟩
        obtain ⟨i,t⟩:=pickW (P:=P) (a:=a) (k:=k) (by omega)
        have :=t.low;have :=t.high
        have b:=prior s.toSize h.toReady t.on (Nat.le_refl _) (by omega) (by omega)
        obtain ⟨g,d⟩:=lowerStroke s (Nat.le_refl _) (by omega) b
        have :=t.clear s.toSize (Nat.le_refl _) (by omega) b
        exact ⟨_,Nat.le_refl _,b,.inl ⟨by omega,by omega,by omega⟩⟩
      rw [left,bit0 p,Nat.add_zero] at l
      obtain ⟨x,g,r,b,y⟩:=leastV s.toSize h.toReady l
      obtain ⟨f,d⟩:=lowerStroke s g (by omega) b
      have :left a k P%2=1:=by rw [left,bit0 p];omega
      exact ⟨_,g,b,.inl ⟨by omega,by omega,by omega⟩⟩
    have y:w a k P%2=1:=by
      apply Classical.byContradiction;intro g
      exact e (.inl ⟨u,by omega,by omega⟩)
    obtain ⟨i,t⟩:=pickW y
    have :=t.low;have :=t.high
    obtain ⟨_,_,f,d,g⟩:=highStroke s (by omega) (by omega) t.on
    exact ⟨_,by omega,t.on,.inl ⟨by omega,by omega,by omega⟩⟩
  by_cases y:w a k P%2=0
  · have l:left a k P%2=0:=by
      by_cases p:P (hi a)
      · have g:v a k P%2≠0:=fun d=>e (.inr ⟨by omega,.inl ⟨p,d,y⟩⟩)
        rw [left,bit1 p];omega
      have g:v a k P%2≠1:=fun d=>q ⟨z,.inl ⟨p,d,y⟩⟩
      rw [left,bit0 p];omega
    obtain ⟨x,g,r,b⟩:=popPoint (P:=P) (l:=hi a+1) (r:=lo a k+a) (by unfold mid at u;omega)
    obtain ⟨_,_,f,d,m⟩:=pass s g r b
    exact ⟨_,by omega,b,.inl ⟨by omega,by omega,by omega⟩⟩
  obtain ⟨i,t⟩:=pickW (P:=P) (a:=a) (k:=k) (by omega)
  have :=t.low;have :=t.high
  by_cases p:P (hi a)
  · by_cases r:v a k P%2=0
    · obtain ⟨f,g,_,d,m⟩:=highStroke s (by omega) (by omega) t.on
      exact ⟨_,by omega,t.on,.inr ⟨by omega,.inl ⟨f.mpr p,by omega,by omega⟩⟩⟩
    obtain ⟨x,l,g,b,d⟩:=leastV s.toSize h.toReady (by omega : v a k P%2=1)
    obtain ⟨f,_,_,m⟩:=takeV s.toSize l (by omega) b
    rw [ite_eq_right (Nat.ne_of_lt g)] at m
    have :=(lowerStroke s l (by omega) b).2
    exact ⟨_,l,b,.inr ⟨by omega,.inl ⟨f.mpr ⟨p,by omega⟩,by omega,by omega⟩⟩⟩
  have j:v a k P%2=i%2:=Classical.byContradiction fun r=>e
    (.inr ⟨by omega,.inr ⟨p,by omega,i,t,r⟩⟩)
  obtain ⟨x,l,g,b,d⟩:=narrow s h.toReady t j
  have :=(lowerStroke s (by omega) (by omega) b).2
  have m:=(takeV s.toSize (by omega : lo a k≤x) (by omega) b).2.2.2
  rw [ite_eq_right (Nat.ne_of_lt g)] at m
  exact ⟨_,by omega,b,.inr ⟨by omega,.inr ⟨fun v=>p v.1,by omega,
    i,t.remains s.toSize l (by omega) b,by omega⟩⟩⟩

theorem law (s : Data a c k n) (h : Bare a c k P) :
    Loss a c off P ↔ base a k P := by
  have :=s.ranges
  refine decideLayer (F:=Bare a c k) (k:=k)
    (fun _ f _ l=>⟨floorStep s f.toRoom l,fun _ p=>f.bound _ p.1⟩)
    (fun _ f _ p=>by have :=f.bound _ p;omega)
    (fun _ f _z=>⟨fun _ l=>quiet s f.toRoom _z.quiet l,avoid s f _z⟩) ?_ h
  intro Q f t
  by_cases j:key a k Q
  · exact .inl ⟨_,by omega,noise s f.toRoom j⟩
  exact .inr (reach s f j t)
#print axioms law
end Span
end
end Current.Wide.Arch

