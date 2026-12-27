import NearLineMiddlePassShift
namespace NearPass.Origin
open Interval NearRim Hall
noncomputable section
variable {a c x y i j l r z b t h m : Nat} {P Q : Board}
set_option maxHeartbeats 1300000


structure Peak (a c h : Nat) (P : Board) : Prop where
  point : P (2*a+k a c+h)
  top : h<c-1
  endpt : ∀ z, 2*a+k a c+h<z → z<3*a → ¬P z

theorem peak (s : Size a c) (w : F a c P%2=1) : ∃ h, Peak a c h P := by
  have := s.width; have := s.offset
  obtain ⟨z,l,r,p,t⟩ := maxPoint (show F a c P≠0 by omega)
  refine ⟨z-(2*a+k a c),?_,?_,?_⟩
  · rwa [Nat.add_sub_of_le l]
  · unfold k at l ⊢; omega
  rwa [Nat.add_sub_of_le l]

theorem Peak.force (s : Size a c) (f : AtZero a c P) (g : Peak a c h P)
    (l : h<i) (j : i≤k a c+h) : P (a+i) := by
  have := s.width;have := s.offset;have := g.top
  exact forced s f.toFrame g.point (by omega) (by unfold k;omega) (by omega) (by omega)

theorem Peak.limit (s : Size a c) (f : AtZero a c P) (g : Peak a c h P) : h<c-2 := by
  have := s.width;have := s.offset;have := g.top
  by_cases v : h<c-2
  · exact v
  have le : c-1<k a c := by unfold k;omega
  have p := g.force s f (i:=k a c+h) (by omega) (by omega)
  exact False.elim (f.last (by rwa [show 2*a-1=a+(k a c+h) by unfold k; omega]))

theorem topDelete (s : Size a c) (f : AtZero a c P) (u : above a P%2=0)
    (w : F a c P%2=1) (e : ¬Signal a c P)
    (v : Peak a c h P) (m : FirstB a P b) (o : b%2=1) (l : b<h) :
    Shift a c P := by
  have := s.width;have := s.offset;have := v.limit s f
  have d : c-1<k a c := by unfold k; omega
  have d' : k a c+h<a := by unfold k; omega
  have p := v.force s f (i:=k a c+h) (by omega) (by omega)
  apply shift s f u (by omega) d' p
  left
  constructor
  · have cnt : pop P (2*a+k a c+h) (3*a)=1 := popSingle (by omega) (by omega) v.point (by
      intro z j r q
      exact Nat.le_antisymm (Nat.le_of_not_lt (fun j' => v.endpt z j' r q)) j)
    rw [shorten s v.top]
    unfold F at w
    rw [Gap.add _ (j:=2*a+k a c+h) (by omega) (by omega),cnt] at w
    omega
  have eq : H a c (cut a c P (a+(k a c+h))) (b+1)+1=H a c P (b+1) :=
    dPop (by omega) (by omega) (by omega) p
  have t := noFlag s f e m o (by omega)
  have r := carry s m (i:=k a c+h) (by omega) (by omega)
  exact ⟨b,b+1,by omega,by omega,r,o,by rw [prefix2 s (keepB s f (by omega) d') r (by omega)],by omega⟩

theorem shortDelete (s : Size a c) (f : AtZero a c P) (u : above a P%2=0)
    (e : ¬Signal a c P) (v : Peak a c h P) (m : FirstB a P b) (r : b≤c-1)
    (o : b%2=1 → h≤b) (j : t≤h) (cnt : pop P (2*a+k a c) (2*a+k a c+t)=1) :
    Shift a c P := by
  have := s.width;have := s.offset;have := v.top
  have d : c-1<k a c := by unfold k; omega
  have d' : k a c+t<a := by unfold k; omega
  have p := v.force s f (i:=k a c+t) (by omega) (by omega)
  apply shift s f u (by omega) d' p
  right
  refine ⟨by rw [shorten s (by omega),cnt],?_⟩
  rintro ⟨i,x,h',l,m',j',n,z⟩
  have eq := unique m' (carry s m (by omega) r)
  have := o (by omega)
  have n' : U a (cut a c P (a+(k a c+t))) x=U a P x := cPop (by omega) (by omega)
  have z' : H a c (cut a c P (a+(k a c+t))) x=H a c P x := cPop (by omega) (by omega)
  exact e ⟨b,x,h',by omega,m,by omega,by omega,by omega⟩

theorem reducePeak (s : Size a c) (f : AtZero a c P) (u : above a P%2=0)
    (e : ¬Signal a c P) (v : Peak a c h P) (m : FirstB a P b) (r : b≤c-1)
    (o : b%2=1 → h≤b) (w : F a c P≠1) : Shift a c P := by
  have := s.width;have := s.offset;have := v.top
  have l : 2*a+k a c+h<3*a := by unfold k;omega
  have y : F a c P≠0 := fun z => popVoid z (by omega) l v.point
  obtain ⟨z,j,t,p,v'⟩ := popMin y
  have lt : z<2*a+k a c+h := by
    have g : z≤2*a+k a c+h := Nat.le_of_not_gt (fun r' => v' _ (by omega) r' v.point)
    by_cases eq : z=2*a+k a c+h
    · apply False.elim; apply w; apply popSingle j t p
      intro i l' r' q; by_cases d : i=z
      · exact d
      by_cases d' : i<z
      · exact False.elim (v' i l' d' q)
      exact False.elim (v.endpt i (by omega) r' q)
    omega
  apply shortDelete s f u e v m r o (t:=z+1-(2*a+k a c)) (by omega)
  apply popSingle j (by omega) p
  intro i g h' q
  exact Nat.le_antisymm (by omega) (Nat.le_of_not_lt (fun d => v' i g d q))

end
end NearPass.Origin
