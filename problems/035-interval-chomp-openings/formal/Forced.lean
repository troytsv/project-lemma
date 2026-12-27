import FixedLayer

namespace Fixed
open JournalSix Interval

variable {P : Board} {a c h l : Nat} {f : Nat → Nat}

/- In the second layer, h+a has only h as a predecessor in the first.
   A possible mate cannot have two first-layer predecessors different from h. -/
theorem force (hc : 0<c) (lt : c<a) (u : l<a) (v : c≤l) (w : a≤2*l)
    (p : Fixed a c P f)
    (sub : ∀ x, seg h (h+l+1) x → P x)
    (sub2 : ∀ x, seg (h+a) (h+2*a) x → P x)
    (first : Matching (seg h (h+l+1)) f)
    (second : Matching (seg (h+a) (h+2*a)) f) :
    f (h+a)=h+a+1 ∧ f h=h+1 := by
  have t : seg (h+a) (h+2*a) (h+a) := ⟨by omega,by omega⟩
  have ht := sub2 _ t
  have b := second.mate _ t
  have j := second.apart _ t
  unfold seg at b
  have rule : ∀ x, h<x → x≤h+l → Hit a c x (f (h+a)) → f h=x := by
    intro x lo hi e
    have i : seg h (h+l+1) x := ⟨by omega,by omega⟩
    have g := first.mate _ i
    unfold seg at g
    have w := p.whole x _ (sub x i) (p.mate _ ht) (.inl e)
    rw [p.invol _ ht] at w
    have r : f x=h := by
      rcases w with w|w <;> have := firstHit w <;> omega
    rw [← r,p.invol _ (sub x i)]
  have e : f (h+a)=h+a+1 := by
    apply Classical.byContradiction
    intro q
    let d := min (f (h+a)-a) (h+l)
    have low : h+2≤d := by unfold d; omega
    have high : d≤h+l := by unfold d; omega
    have reach : f (h+a)+c+1≤d+2*a := by unfold d; omega
    have start : d+a≤f (h+a) := by unfold d; omega
    have e1 := rule d (by omega) high (shift (by omega) (by omega))
    have e2 := rule (d-1) (by omega) (by omega) (shift (by omega) (by omega))
    omega
  exact ⟨e,rule (h+1) (by omega) (by omega) (shift (by omega) (by omega))⟩

theorem obstruction (hc : 0<c) (lt : c<a) (u : l<a) (v : c≤l) (w : a≤2*l)
    (p : Fixed a c P f)
    (sub : ∀ x, seg h (h+l+1) x → P x)
    (sub2 : ∀ x, seg (h+a) (h+2*a) x → P x)
    (first : Matching (seg h (h+l+1)) f)
    (second : Matching (seg (h+a) (h+2*a)) f) :
    c=1 ∨ c%2=0 := by
  have b := (force hc lt u v w p sub sub2 first second).2
  have g := p.after (sub h ⟨by omega,by omega⟩)
  rw [b] at g
  have d : Matching (seg (h+2*a-c+2) (h+2*a)) f := by
    have eq : (fun y => seg (h+a) (h+2*a) y ∧
      remaining a c (remaining a c P h) (h+1) y) =
      seg (h+2*a-c+2) (h+2*a) := by
      funext y; apply propext
      constructor
      · rintro ⟨⟨left,right⟩,⟨_,n⟩,m⟩
        have v0 : y>h+2*a-c := by
          by_cases e : y≤h+2*a-c
          · exact False.elim (n (shift left (by omega)))
          omega
        refine ⟨?_,right⟩
        by_cases e : y≤h+2*a-c+1
        · exact False.elim (m (shift (by omega) (by omega)))
        omega
      · rintro ⟨i,j⟩
        have e : seg (h+a) (h+2*a) y := ⟨by omega,j⟩
        refine ⟨e,⟨sub2 _ e,?_⟩,?_⟩
        · intro t
          have z := low (show Hit a c h y from t) (by omega) (by omega)
          omega
        · intro t
          have z := low (show Hit a c (h+1) y from t) (by omega) (by omega)
          omega
    rw [← eq]
    exact second.rest (fun _ t => t.1) (fun _ q =>
      ⟨second.mate _ q.1,g.mate _ q.2⟩)
  have t := even d
  omega

theorem rayNecessary (hc : 0<c) (lt : c<a) (q : available a c allPts) :
    a%2=0 ∧ (c=1 ∨ c%2=0) := by
  obtain ⟨f,p⟩ := q
  obtain ⟨b,t⟩ := rays lt p
  have par := even b.toMatching
  have e : seg 0 (0+(a-1)+1) = seg 0 a := by rw [show 0+(a-1)+1=a by omega]
  have first : Matching (seg 0 (0+(a-1)+1)) f := e.symm ▸ b.toMatching
  have second : Matching (seg (0+a) (0+2*a)) f := by simpa using t.toMatching
  exact ⟨by omega,obstruction hc lt (by omega) (by omega) (by omega) p
    (fun _ _ => trivial) (fun _ _ => trivial) first second⟩

theorem originalNecessary (hc : 0<c) (lt : c<a) (q : available a c (init a c)) :
    a%2=0 ∧ c=1 := by
  obtain ⟨f,p⟩ := q
  obtain ⟨ev,w,b,t⟩ := levels hc lt p
  have par := even b.toMatching
  have first : Matching (seg a (a+(a-c)+1)) f := by
    rw [show a+(a-c)=2*a-c by omega]
    exact b.toMatching
  have second : Matching (seg (a+a) (a+2*a)) f := by
    rw [show a+a=2*a by omega,show a+2*a=3*a by omega]
    exact t.toMatching
  have e := obstruction hc lt (by omega) (by omega) (by omega) p
    (by rintro x ⟨s,t⟩; exact ⟨by omega,gen (by omega) (by omega)⟩)
    (by rintro x ⟨s,t⟩; exact ⟨by omega,(member ⟨hc,lt,by omega⟩ _).mpr (by omega)⟩)
    first second
  exact ⟨ev,by omega⟩

end Fixed
