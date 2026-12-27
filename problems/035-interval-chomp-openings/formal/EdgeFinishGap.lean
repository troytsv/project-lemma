import EdgeFinishCount
import EdgeFinishPairs
namespace Rim.EdgeFinish
open Interval EdgePass EdgeEnds
noncomputable section
variable {a c x y z i j : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


theorem toLone (s : Size a c) (f : Floor a c P) (u : AllLow a c P)
    (r : Below a c (2*a) P) (v : ¬P a) (t : toe a P=1)
    (w : ∀ x, a+c+2≤x → x<2*a → P x) :
    Good a c (duo a c P (a+1) 3) := by
  have := s.width; have := s.offset
  apply loneGood s
  refine ⟨floorD s f (by omega) (by omega) (by omega) (by omega),?_,
    (duo_eq ..).mpr ⟨u c (by omega),by unfold Gone D; omega⟩,
    (duo_eq ..).mpr ⟨onToe t,by unfold Gone D; omega⟩,?_⟩
  · have h : ∀ i, (4≤i ∧ i<a+4-2*c) ∨ high a c i → duo a c P (a+1) 3 i := by
      intro i k
      unfold high at k
      rw [duo_eq]
      refine ⟨?_,by unfold Gone D; omega⟩
      rcases k with k|k
      · exact u _ k.2
      exact w i (by omega) k.2
    intro x y e
    unfold leftPair Adj at e
    exact iff_of_true (h x (by unfold high; omega)) (h y (by unfold high; omega))
  intro x p
  have d := r x p.1.1
  have ne : x≠a := fun e => v (e ▸ p.1.1)
  unfold duo cut D at p; unfold plain at d; unfold pin high; omega

theorem gapPair (s : Size a c) (e : BaseSupport a c)
    (b : Shut a c P) (f : Floor a c P) (u : AllLow a c P)
    (r : Below a c (2*a) P) (k : edge a P=1) (t : toe a P=1)
    (z : Z a c P%2=0) (w : ∀ x, a+c+2≤x → x<2*a → P x)
    (hx : zed a c x) (hy : a+c+2≤y) (h : y<2*a) (p : P x) :
    Good a c (duo a c P x y) := by
  have := s.width; have := s.offset; have := s.odd; have := s.even
  obtain ⟨l,m⟩ := hx
  have q := w y hy h
  have d : ¬D a c x y := by unfold D; omega
  have sz : pop P (a+c+2) (2*a) = 2*a-(a+c+2) := popfull w
  have sm : pop (duo a c P x y) (a+c+2) (2*a)+1=pop P (a+c+2) (2*a) := by
    rw [←dPop (a:=a) (c:=c) (by omega) hy h q,swapped]
    exact congrArg (·+1) (cPop (by omega) (by omega))
  have zz := cntZ (by omega) (by omega) p q d
  rw [ite_eq_left (by omega),ite_eq_right (by omega)] at zz
  have ee : edge a (duo a c P x y)=1 := by
    unfold duo; rw [sameEdge s (by omega) (by unfold rim; omega),
      sameEdge s (by omega) (by unfold rim; omega),k]
  have bb : Shut a c (duo a c P x y) := (b.after s x).after s y
  have ff := floorD (x:=x) (y:=y) s f (by omega) (by omega) (by omega) (by omega)
  have uu : AllLow a c (duo a c P x y) :=
    fun i hi => (duo_eq ..).mpr ⟨u _ hi,by unfold Gone D; omega⟩
  by_cases j : x=a+2
  · subst x
    apply e.three bb ff uu (fun i g => r i g.1.1) ee _ (by omega) (by omega)
    unfold duo; rw [sameToe s (by omega) (by omega),goneToe s]
  have tt := (sameHeads (P:=P) (x:=x) (y:=y) s (by omega) (by omega) (by omega) (by omega)).2
  apply e.two bb ff uu _ ee (by omega) (by omega)
  · have m : pop (duo a c P x y) (a+c+2) (2*a+2)=pop (duo a c P x y) (a+c+2) (2*a) := by
      rw [popAdd _ (show a+c+2≤2*a by omega) (show 2*a≤2*a+2 by omega)]
      rw [pop0 (l:=2*a) (by
        intro i l' _ g
        have m := r i g.1.1; unfold plain at m; omega),Nat.add_zero]
    omega
  intro i g
  have m := r i g.1.1; unfold plain at m ⊢; omega

theorem support (s : Size a c) (e : BaseSupport a c) : Support a c := by
  have := s.width; have := s.offset; have := s.even; have := s.odd
  refine ⟨e,?_⟩
  intro P b f u r v j t z w
  have h : edge a P=1 := by unfold edge; rw [bit0 v,bit1 j]
  obtain ⟨n,o⟩ := fullNO s u
  refine Play.all (safeN s f (by omega)) ?_
  intro x p
  by_cases m : mark a c (cut a c P x)
  · exact .exit m
  obtain ⟨l,q⟩ := must s f (by omega) t p m
  have a0 := u 3 (by omega)
  have g := r _ p
  unfold plain at g
  by_cases k : x≤c
  · have p0 := u (c+2) (by omega)
    refine .pick (survives p0 (by omega) (by omega)) ?_
    apply anchorFour s f (by omega) (by omega) h t l k ⟨by omega,by omega⟩ p p0
      (mustZ s f (by omega) l k p m)
    intro i pi
    have m := r i pi.1.1; unfold plain at m ⊢; unfold duo cut D at pi; omega
  by_cases i : x<a
  · refine .pick (survives a0 (by omega) (by omega)) ?_
    change Good a c (duo a c P x 3)
    rw [swapped]
    apply anchorFour s f (by omega) (by omega) h t (by omega) (by omega)
      ⟨by omega,by omega⟩ a0 p (by rw [truncZ s (onToe t)])
    intro i pi
    have m := r i pi.1.1; unfold plain at m ⊢; unfold duo cut D at pi; omega
  have ne : x≠a := fun d => v (d ▸ p)
  by_cases d : x=a+1
  · subst x
    exact .pick (survives a0 (by omega) (by omega)) (toLone s f u r v t w)
  by_cases y : x<a+c+1
  · exact .pick (survives (w (a+c+2) (by omega) (by omega)) (by omega) (by omega))
      (gapPair s e b f u r h t z w ⟨by omega,y⟩ (by omega) (by omega) p)
  refine .pick (survives (onToe t) (by omega) (by omega)) ?_
  change Good a c (duo a c P x (a+2))
  rw [swapped]
  exact gapPair s e b f u r h t z w ⟨by omega,by omega⟩ (by omega) (by omega) (onToe t)

#print axioms support

end
end Rim.EdgeFinish
