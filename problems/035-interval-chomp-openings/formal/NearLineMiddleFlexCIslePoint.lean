import NearLineMiddleFlexCIsleNear
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n w : Nat} {P Q R : Board}
set_option maxHeartbeats 1900000
namespace Isle
open Anchor.Reserve Switch Tall
variable {u v q d : Nat}

theorem ends (s : Size a c) (g : BriefPoint a c P) :
    pop P (3*a) (3*a+(c-4))%2=1 := by
  have := s.offset
  obtain ⟨u,l,p,⟨d,r⟩,m⟩:=g
  have :=Tall.runCount r
  rw [Gap.add _ (j:=3*a+u) (by omega) (by omega),
      popSingle (l:=3*a+u) (by omega) (by omega) p (by
        intro z b v p;exact Classical.byContradiction fun n=>m z (by omega) v p)]
  omega

theorem afterFirst (s : Size a c) (r : Ready a c P ∨ BriefPoint a c P)
    (p : P (3*a)) (q : P (3*a+1))
    (e : ∀ z,3*a+2≤z → z<3*a+(c-2) → (Q z ↔ P z)) : Ready a c Q := by
  have :=s.offset;have :=s.even
  by_cases h : Q (3*a+(c-4))
  · exact .inl h
  right;intro y
  have b : pairs P (3*a+2) (3*a+(c-4)) := by
    intro z l u j
    rw [←e _ l (by omega),←e _ (by omega) (by omega)]
    exact y _ l u j
  rcases r with r|g
  · exact h ((e _ (by omega) (by omega)).mpr (r.resolve_right (fun f=>f b)))
  have m :=ends s g
  have d : pairs P (3*a) (3*a+(c-4)) := by
    intro z l u j
    by_cases h : z=3*a
    · subst z;exact iff_of_true p q
    exact b _ (by omega) u (by omega)
  have :=d.even (by omega)
  omega

theorem rewire (s : Size a c) (r : Dawn a c P) (rd : Ready a c P ∨ BriefPoint a c P)
    (pin : ¬P (3*a+(c-2))) (g : j<c-2) (p : P (3*a+j)) (d : u%2=0) (l : u≤c-6)
    (full : ∀ z,3*a≤z → z≤3*a+u → P z ∧ z≠3*a+j)
    (gap : ¬(P (3*a+(u+1)) ∧ 3*a+(u+1)≠3*a+j))
    (m : ∀ z,3*a≤z → z<3*a+(c-2) → (Q z ↔ P z ∧ z≠3*a ∧ z≠3*a+j)) :
    Dawn a c Q ∧ Ready a c Q := by
  have :=s.width;have :=s.offset;have :=s.even
  obtain ⟨h,b,t⟩:=r
  have low : P (3*a) := (full _ (by omega) (by omega)).1
  have next:=head t (by omega) low
  have a' : u<j := Nat.lt_of_not_ge (fun v=>(full (3*a+j) (by omega) (by omega)).2 rfl)
  constructor
  · by_cases early : 3*a+u+1<h
    · have q : P (3*a+u+1) := by
        apply Classical.byContradiction;intro e
        have z := boundary t (by omega) early e
        rw [popfull (fun z j h=>(full _ j (by omega)).1)] at z
        omega
      rw [Nat.add_assoc] at q
      have y : j=u+1 := Classical.byContradiction (fun n=>gap ⟨q,by omega⟩)
      by_cases lim : h≤3*a+(c-2)
      · refine ⟨h,b,?_⟩
        apply reroute t (z:=3*a+j) (by omega) (by omega) (by omega) _ (fun z l h=>m _ l (by omega))
        intro z l u;by_cases y : z=3*a+j
        · exact y.symm ▸ p
        exact (full z l (by omega)).1
      -- The Dawn hypothesis may extend beyond the low interval.
      rcases t.trim (i:=3*a+(c-2)) (by omega) (by omega) with v|⟨_,_,_,_,_,v,_,n⟩
      · have b' := reroute v (z:=3*a+j) (by omega) (by omega) (by omega) (Q:=Q)
          (by intro z l u;by_cases g : z=3*a+j;exact g.symm ▸ p;exact (full z l (by omega)).1) m
        exact ⟨_,by omega,b'⟩
      exact False.elim (pin n)
    have init : Trace Q (3*a) (3*a+1) 1 := .skip .empty (by rw [m _ (by omega) (by omega)];omega)
    refine ⟨3*a+u+1,by omega,Trace.weaken (m:=1) ?_ (by omega)⟩
    apply init.extend (by omega) (by omega) (by omega) _
      (by omega)
    intro z j k o
    have a1 :=full z (by omega) (by omega)
    have a2 :=full (z+1) (by omega) (by omega)
    rw [m _ (by omega) (by omega),m _ (by omega) (by omega)]
    exact iff_of_true ⟨a1.1,by omega,a1.2⟩ ⟨a2.1,by omega,a2.2⟩
  by_cases z : u=0
  · subst u
    have v : j=1 := Classical.byContradiction (fun n=>gap ⟨next,by omega⟩)
    apply afterFirst s rd low next
    intro z l h;rw [m _ (by omega) h,and_iff_left (by omega)]
  right;intro pair
  have r : Q (3*a+u) := (m _ (by omega) (by omega)).mpr
    ⟨(full _ (by omega) (by omega)).1,by omega⟩
  have q:=(pair _ (by omega) (by omega) (by omega)).mp r
  rw [Nat.add_assoc] at q
  exact gap ⟨((m _ (by omega) (by omega)).mp q).1,((m _ (by omega) (by omega)).mp q).2.2⟩

#print axioms rewire
end Isle
end
end NearPass.Index
