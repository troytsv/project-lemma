import EightHeadSolo

namespace EightHeadCore
open Interval
open Rim hiding ground
open MiddlePass
noncomputable section
variable {a c x y i j b v r t z : Nat} {P : Board}
set_option maxHeartbeats 1000000
open MiddlePass.High

-- MiddleHighAChoose with the lower offset bound relaxed to eight.
theorem choose (s : Range a c) (u : Win a c r P) (f : FanLaw a c)
    (l : b<c-2) (m : MinB a P b) (v : b<r) (q : P (a+k a c+b)) (i : b<x) (h : x<c-1)
    (j : x≠r) (z : ∀ w, b<w → w<r → P (a+k a c+w) → x≤w)
    (e : b%2=0 ∨ ∃ t, b<t ∧ t<d a c ∧ U a P t%2=0) : False := by
  have := s.width; have := s.offset; have := s.odd; have := s.even; have := u.lt
  have p := survives (a:=a) (c:=c) (x:=k a c+r)
    (u.base (k a c+x) (by unfold k; omega) (.inr (by unfold k; omega))) (by omega) (by unfold k; omega)
  let Q := duo a c P (k a c+r) (k a c+x)
  have keep : ∀ t, t≤k a c → U a Q t = U a P t := by
    intro t h; apply popEq; intro y d g
    exact ⟨fun b => b.1.1,fun b => ⟨⟨b,by unfold D k at *; omega⟩,by unfold D k at *; omega⟩⟩
  apply u.stop (x:=k a c+x)
  refine ⟨p,single (P:=Q) (b:=b) s ⟨(u.field.cutAt (Nat.zero_le _)).cutAt (Nat.zero_le _),
    l,evenGround s u (by unfold k;omega) p,by rw [keep _ (by omega)]; exact coveredOdd s u f,
    ?_,⟨⟨q,by unfold D k; omega⟩,by unfold D k; omega⟩,?_⟩⟩
  · intro y g
    by_cases o : y<a
    · exact .inl o
    by_cases a' : y<a+k a c
    · have t : b≤y-a := by
        by_cases n : b≤y-a
        · exact n
        exact False.elim (m.2 (y-a) (by omega) (by rw [show a+(y-a)=y by omega];exact g.1.1))
      exact .inr (.inl ⟨by omega,a'⟩)
    have g₁ := g.1.2; have g₂ := g.2; have ne := noC s u g.1
    have ub : y-(a+k a c)<r ∧ y-(a+k a c)<x := by unfold D k at *; omega
    have pv : P (a+k a c+(y-(a+k a c))) := by
      rw [show a+k a c+(y-(a+k a c))=y by omega]; exact g.1.1
    have lb := least s u f l m ub.1 pv
    by_cases g' : b<y-(a+k a c)
    · have := z _ g' ub.1 pv; omega
    omega
  rcases e with d'|⟨t,w,y,g⟩
  · left
    have h₁ := dPop (a:=a) (c:=c) (l:=k a c+b+1) (r:=a) (by omega) (by omega) (by unfold k; omega) u.win.1
    have h₂ := dPop (a:=a) (c:=c) (l:=k a c+b+1) (r:=a) (by omega) (by omega) (by unfold k; omega) p
    rw [popfull (P:=P) (by intro y f g; exact u.base _ g (.inr (by unfold k at f; omega)))] at h₁
    unfold Q duo; unfold k at *; omega
  right
  refine ⟨t,w,y,?_,by rw [keep _ (by unfold d k at *; omega)];exact g⟩
  unfold d at y
  exact ⟨⟨u.base t (by omega) (.inl y), by unfold D k; omega⟩,by unfold D k; omega⟩

theorem cutOff (s : Range a c) (u : Win a c r P) (f : FanLaw a c)
    (l : b<c-2) (m : MinB a P b) (v : b<r) (q : P (a+k a c+b))
    (e : b%2=0 ∨ ∃ t, b<t ∧ t<d a c ∧ U a P t%2=0 ∧
      pop P (a+k a c+t) (a+k a c+r)%2=1) : False := by
  have := s.width; have := s.offset; have := u.lt
  by_cases p : pop P (a+k a c+(b+1)) (a+k a c+r)≠0
  · obtain ⟨y,i,j,g,w⟩ := popMin p
    apply choose s u f l m v q (x:=y-(a+k a c)) (by omega) (by omega) (by omega)
    · intro t lb ub r'
      by_cases h : y-(a+k a c)≤t
      · exact h
      exact False.elim (w _ (by omega) (by omega) r')
    rcases e with h|⟨t,i,j,g,_⟩
    · exact .inl h
    exact .inr ⟨t,i,j,g⟩
  have none : ∀ t, b<t → t<r → P (a+k a c+t) → False := by
    intro t i j g
    exact popVoid (Classical.byContradiction (fun z => p z) :
      pop P (a+k a c+(b+1)) (a+k a c+r)=0) (by omega) (by omega) g
  rcases e with h|⟨t,i,j,g,w⟩
  · have := s.even
    have spare : ∃ x, b<x ∧ x<c-1 ∧ x≠r := by
      by_cases d : b+1=r
      · exact ⟨b+2,by omega,by omega,by omega⟩
      exact ⟨b+1,by omega,by omega,d⟩
    obtain ⟨x,lb,ub,n⟩ := spare
    exact choose s u f l m v q lb ub n (fun _ k l z => False.elim (none _ k l z)) (.inl h)
  obtain ⟨y,i',j',g'⟩ := popPoint (show pop P (a+k a c+t) (a+k a c+r)≠0 by omega)
  exact none (y-(a+k a c)) (by omega) (by omega) (by rwa [show a+k a c+(y-(a+k a c))=y by omega])


-- MiddleHighA with the lower offset bound relaxed to eight.
theorem next (s : Range a c) (u : Win a c r P) (f : FanLaw a c)
    (l : b<c-2) (m : MinB a P b) (v : b<r) (q : P (a+k a c+b)) :
    U a P (c-1)=1 := by
  have := s.width; have := s.offset
  have h := gate (t:=c-1) s u (by omega) (by unfold d; omega)
  have j := short s u f
  have e : U a P (b+1)=1 := by
    apply popSingle (by omega) (by omega) m.1
    intro y i g p
    by_cases z : y=a+b
    · exact z
    exact False.elim (m.2 (y-a) (by omega) (by rwa [show a+(y-a)=y by omega]))
  by_cases z : pop P (a+(b+1)) (a+(c-2))=0
  · unfold U at *
    rw [Gap.add _ (j:=a+(b+1)) (by omega) (by omega),e,z] at j
    have h' := Gap.add P (l:=a) (j:=a+(b+1)) (r:=a+(c-2)) (by omega) (by omega)
    rw [e,z] at h'
    have g := proper P (a+(c-2))
    rw [show a+(c-1)=a+(c-2)+1 by omega,pop,ite_eq_left (show a≤a+(c-2) by omega)] at h ⊢
    omega
  obtain ⟨y,i,j',p,w⟩ := popMin z
  have t : U a P (y+1-a)=2 := by
    unfold U at *
    rw [show a+(y+1-a)=y+1 by omega,pop,ite_eq_left (show a≤y by omega),bit1 p,
      Gap.add _ (j:=a+(b+1)) (by omega) (by omega),e,pop0 w]
  have g := test (x:=y+1-a) s u f (by omega)
  exact False.elim (cutOff s u f l m v q (.inr ⟨y+1-a,by omega,by unfold d; omega,by omega,by omega⟩))

theorem highLaw {a c : Nat} (s : Range a c) (f : FanLaw a c) : HighLaw a c := by
  intro P h r l p
  have u : Win a c r P := ⟨h,l,p⟩
  have := s.width; have := s.offset
  obtain ⟨b,k,m⟩ := minLow s u f
  refine ⟨fun _ l t => missing s u l t,gate s u (by omega) (by unfold d; omega),
    short s u f,far s u f,⟨b,k,m,?_,fun _ l p => least s u f k m l p,
    fun l p => next s u f k m l p⟩,fun _ h => test s u f h⟩
  by_cases e : b%2=0
  · obtain ⟨i,j⟩ := evenBad s u f k m e
    exact False.elim (cutOff s u f k m i j (.inl e))
  omega

#print axioms highLaw
end
end EightHeadCore
