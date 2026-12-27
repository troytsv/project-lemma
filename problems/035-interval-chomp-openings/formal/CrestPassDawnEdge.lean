import CrestPassDawnLast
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


theorem hiPt {Q : Board} (l : 2≤i) (t : i<m) (p : Q i) :
    ∃ j, 2≤j ∧ j<m ∧ Q j ∧ ∀ x, j<x → x<m → ¬Q x := by
  induction m with
  | zero => omega
  | succ m ih =>
    by_cases d : Q m
    · exact ⟨m,by omega,by omega,d,by intros;omega⟩
    have u : i≠m := by intro z;subst i;exact d p
    obtain ⟨j,v,w,g,h⟩:=ih (by omega)
    refine ⟨j,v,by omega,g,?_⟩
    intro x t r
    by_cases b : x=m
    · subst x;exact d
    exact h _ t (by omega)

theorem edge (s : Bounds a c k m) (h : Rail a c k P) (d : hs a P%2=0)
    (v : P (4*a+k+m)) (_z : ¬P (3*a+2)) :
    ∃ b, 2≤b ∧ b<m ∧ P (3*a+b) ∧
      ∀ i, b<i → i<m → ¬P (3*a+i) := by
  have :=s.l
  obtain ⟨i,r,t⟩:=FifthHigh.singleton s h (by omega) (by omega) v d
  exact hiPt (Q:=fun i=>P (3*a+i)) (by omega) (by omega : i<m) r

theorem next (s : Bounds a c k m) (h : Rail a c k P) (d : hs a P%2=0)
    (v : P (4*a+k+m)) (z : ¬P (3*a+2)) (f : Full a k m P)
    (g : Start a m i P) (e : i%2=1) :
    ∃ j, P (3*a+j) ∧ Odd a c k (cut a c P (3*a+j)) ∧
      Sunny a k m (cut a c P (3*a+j)) := by
  have :=s.l;have :=s.w;have :=s.offset;have :=s.sum
  obtain ⟨b,l,u,p,w⟩:=edge s h d v z
  refine ⟨b,p,⟨h.trim s (by omega) (by omega) (.inl (by omega)),fun p=>z p.1,?_,?_⟩,
    fun j l u=>⟨f _ l u,by unfold D;omega⟩,?_⟩
  · rw [dual s p (by omega) (by omega)];omega
  · unfold ys
    rw [popSingle (x:=4*a+k+m) (by omega) (by omega) ⟨v,by unfold D;omega⟩]
    intro y a₀ b₀ r
    apply Classical.byContradiction;intro t
    have j:=r.2;unfold D at j
    exact w (y-(4*a+k)) (by omega) (by omega) (h.link s r.1 (by omega) b₀
      (by omega) (by omega) (by omega) (by omega))
  obtain ⟨t,q,o,g₀⟩:=g
  by_cases y : i=b
  · subst i
    refine ⟨m,⟨by omega,by omega,⟨h.link s v (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega),by unfold D;omega⟩,?_⟩,.inr rfl⟩
    intro j a₀ b₀ r
    rcases Nat.lt_trichotomy j b with c|c|c
    · exact g₀ _ a₀ c r.1
    · subst j;exact r.2 (.inl rfl)
    exact w _ c b₀ r.1
  exact ⟨i,⟨t,q,⟨o,by unfold D;omega⟩,fun j l u r=>g₀ _ l u r.1⟩,.inl e⟩

#print axioms next
end Dawn

end
end Screen.DuoPass.FifthHigh
