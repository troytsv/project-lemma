import FirstAlign
namespace Layers
open Interval
noncomputable section
variable {a c r x y v w t j b i k n : Nat} {P Q : Board}

theorem lowTwo (e : first a r P b) (k : low a r P≠1) :
    ∃ i, b<i ∧ i<r ∧ left a P (i+1)=2 := by
  have h := e.1
  have u := leftStart e
  unfold left at u
  unfold low at k
  rw [Gap.add _ (j:=b+1) (by omega) (by omega),u] at k
  obtain ⟨i,l,v,p,m⟩ := popMin (P:=T a P) (l:=b+1) (r:=r) (by omega)
  refine ⟨i,l,v,?_⟩
  unfold left
  rw [Gap.add _ (l:=0) (j:=b+1) (by omega) (by omega),u,
    popSingle (x:=i) l (by omega) p (by
      intro j d h q; have : i≤j := Nat.le_of_not_gt fun k => m _ d k q; omega)]

theorem spare (s : Full a c r Q) (e : bot a Q%2=1) (w : Loss a c off Q)
    (f : first a r Q b) (z : firstHigh a r Q (b+r)) (k : b%2=0 → low a r Q≠1) :
    ∃ y, b+r<y ∧ y<a ∧ Q y ∧ ∀ i, b+r<i → i<y → ¬Q i := by
  by_cases v : pop Q (b+r+1) a≠0
  · exact popMin v
  obtain ⟨l,u,p,_⟩ := z
  have odd : b%2=0 := by
    unfold bot at e
    rw [Gap.add _ (j:=b+r+1) (by omega) (by omega),
      popfull (l:=0) (r:=b+r+1) (fun _ _ i => s.below _ u p _ (by omega))] at e
    have := s.er; omega
  obtain ⟨i,d,h,t⟩ := lowTwo f (k odd)
  have hi : right a r Q (i+1)=0 := by
    apply pop0
    intro j m n q
    have u := contains (show b+r+1≤j by omega) n (s.below _ n q _ (Nat.le_refl _))
    omega
  exact False.elim (oddCut s e w (x:=i+1) (by omega) (by omega))

theorem frontOne (s : Full a c r Q) (f : first a r Q b)
    (z : firstHigh a r Q (b+r)) (k : b%2=0 → low a r Q≠1) (m : low a r Q%2=1)
    (u : b+r<y) (v : y<a) (t : ∀ i, b+r<i → i<y → ¬Q i) :
    ok a r (cut a c Q y) := by
  have hy : r<y := by omega
  have g := chopL (P:=Q) s.toRange hy v
  have a1 := g.counts
  obtain ⟨l,h,p,e⟩ := z
  have a2 : high a r (cut a c Q y)=1 := by
    refine popSingle l h ((chop s.toRange hy v h).mpr ⟨p,u⟩) ?_
    intro i d j q
    obtain ⟨r1,r2⟩ := (chop s.toRange hy v j).mp q
    exact Nat.le_antisymm (Nat.le_of_not_gt fun z => t i z r2 (s.below _ j r1 i (Nat.le_refl _)))
      (Nat.le_of_not_gt fun z => e _ d z r1)
  refine ⟨by omega,?_,?_⟩
  · rintro ⟨x,b',i,⟨d,q⟩,_⟩
    by_cases bx : x≤b
    · have w : left a (cut a c Q y) x=0 := pop0 fun z _ l p => f.2.2 _ (by omega) p.1
      omega
    have w : right a r (cut a c Q y) x=0 := by
      apply pop0; intro j i h1 p1
      obtain ⟨r1,r2⟩ := (chop s.toRange hy v h1).mp p1
      exact t j (by omega) r2 (s.below _ h1 r1 j (Nat.le_refl _))
    omega
  · rintro ⟨d,_,j,h,q,_⟩
    have := f.le h.2.1.1
    have := (g.head h).le f.2.1
    exact k (by omega) (by omega)

theorem late (s : Full a c r P) (e : bot a P%2=0) (g : ok a r P)
    (u : r<x) (v : x<a) (p : P x) (w : Loss a c off (cut a c P x)) :
    ∃ y, cut a c P x y ∧ Full a c r (duo a c P x y) ∧
    bot a (duo a c P x y)%2=0 ∧ ok a r (duo a c P x y) := by
  let Q := cut a c P x
  have t : Full a c r Q := s.chopAt u v
  have eq := bd v p c
  have eq0 : bot a Q%2=1 := by unfold Q; omega
  obtain ⟨m,n⟩ := oddCounts t eq0 w
  obtain ⟨b,f⟩ := firstOf (P:=Q) (a:=a) (r:=r) (by omega)
  obtain ⟨j,l,h,q,d⟩ := popMin (show high a r Q≠0 by omega)
  have hh : firstHigh a r Q j := ⟨l,h,q,d⟩
  have ss := chopL (P:=P) s.toRange u v
  have zz : firstHigh a r P j := by
    have := ((chop s.toRange u v h).mp q).2
    exact ⟨l,h,q.1,fun i k g p => d i k g ((chop s.toRange u v (by omega)).mpr ⟨p,by omega⟩)⟩
  have h0 := align s g t eq0 w ss f hh zz
  subst j
  have j0 : b%2=0 → low a r Q≠1 := by
    intro o
    rw [ss.counts]
    exact notOne s g (ss.head f) zz o
  obtain ⟨y,a1,a2,a3,a4⟩ := spare t eq0 w f hh j0
  have := bd a2 a3 c
  exact ⟨y,a3,t.chopAt (by omega) a2,by change bot a (cut a c Q y)%2=0; omega,
    frontOne t f hh j0 m a1 a2 a4⟩

end
end Layers
