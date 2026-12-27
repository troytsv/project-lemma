import GapPassFrontSpare
namespace Screen.Coast.GapPass
open Interval Current.Wide.Arch Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k n m r i j t x y z : Nat} {P R : Board}
set_option maxHeartbeats 3400000
set_option maxRecDepth 5000

open CrestPass

open Narrow
namespace Solo


structure Cloud (a c k n i j : Nat) (P : Board) : Prop extends Link a c k n i j P where
  q : ∀ m, m<k+n → m≠j → P (3*a+m)
  same : P (4*a) ↔ P (3*a+k+n)
  hs : pop (CrestPass.hole a P) 1 (a+1)%2=1
  left : pop P (4*a+2) (4*a+n+1)%2=1
  right : pop P (4*a+k+1) (5*a+1)%2=1
  early : ¬goodAt a c off P (3*a+1)

theorem Cloud.reduce (s : Bounds a c k n) (h : Cloud a c k n i j P)
    (p : P x) (l : 3*a+1<x) (u : x≤4*a) (v : x≤3*a+n ∨ 3*a+k<x)
    (b : 4*a<y) (w : cut a c P x y)
    (e : pop (duo a c P x y) (4*a+2) (4*a+n+1)%2=0)
    (g : pop (duo a c P x y) (4*a+k+1) (5*a+1)%2=0) :
    Answer a c P x y := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.g;have :=h.u;have :=h.l
  let R:=duo a c P x y
  refine ⟨p,w,?_⟩
  have f : Room a c (3*a) R := CrestPass.kept s.toSize h.f (by omega) (by omega)
  have q : R (3*a) :=⟨⟨h.q 0 (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have q' : R (3*a+1) :=⟨⟨h.q 1 (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have v (m) (l:n<m) (u:m≤k) : R (3*a+m) :=
    ⟨⟨h.q _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have gap : ∃ m, 2≤m ∧ m≤n ∧ ¬R (3*a+m) :=⟨j,by omega,h.u,fun d=>h.gap d.1.1⟩
  have hs := oneAbove (by omega) u p b h.hs c
  by_cases r : R (5*a)
  · have d := r.1.2
    unfold D at d
    refine Tandem.bothEven s f q q' ?_ (fun z v=>by have :=h.cap _ v.1.1;omega) e g hs v gap
    unfold duo cut D;rw [h.same];exact and_congr (and_congr_right fun _=>by omega) (by omega)
  rw [grow _ (by omega),bit0 r,Nat.add_zero] at g
  refine bothFree s (Screen.DuoPass.FifthHigh.pureY s) f q q' ?_ e g hs v gap
  intro z t
  have z' : z≠5*a:=fun d=>r (d ▸ t)
  have :=h.cap _ t.1.1;omega

theorem Cloud.exchange (s : Bounds a c k n) (h : Cloud a c k n i j P) (p : P x)
    (l : 3*a+1<x) (u : x≤4*a)
    (v : x≤3*a+n ∨ 3*a+k<x)
    (b : pop (cut a c P x) (4*a+2) (4*a+n+1)%2=0 ∧
          pop (cut a c P x) (4*a+k+1) (5*a+1)%2=1 ∨
        pop (cut a c P x) (4*a+2) (4*a+n+1)%2=1 ∧
          pop (cut a c P x) (4*a+k+1) (5*a+1)%2=0) :
    ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.g;have :=h.u;have :=h.l
  rcases b with b|b
  · obtain ⟨z,d,m,t⟩:=popPoint (show pop (cut a c P x) (4*a+k+1) (5*a+1)≠0 by omega)
    refine (h.reduce s p l u v (by omega) t ?_ ?_).reject
    · rw [popEq (Q:=cut a c P x) (by intro z l u;exact and_iff_left (by unfold D;omega))]
      exact b.1
    have :=popDrop (Q:=duo a c P x z) d m t (by intro z l u;exact and_congr_right fun _=>by unfold D;omega)
    omega
  obtain ⟨z,d,m,t⟩:=popPoint (show pop (cut a c P x) (4*a+2) (4*a+n+1)≠0 by omega)
  refine (h.reduce s p l u v (by omega) t ?_ ?_).reject
  · have :=popDrop (Q:=duo a c P x z) d m t (by intro z l u;exact and_congr_right fun _=>by unfold D;omega)
    omega
  rw [popEq (Q:=cut a c P x) (by intro z l u;exact and_iff_left (by unfold D;omega))]
  exact b.2




theorem Cloud.pairX (s : Bounds a c k n) (h : Cloud a c k n i j P)
    (l : 3*a+n<x) (u : x≤3*a+k) (p : P x)
    (r : 4*a+i≤y) (v : y<4*a+j) (q : P y) : Answer a c P x y := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.g;have :=h.u;have :=h.l
  refine ⟨p,⟨q,by unfold D;omega⟩,xEven s (CrestPass.kept s.toSize h.f (by omega) (by omega))
    ⟨⟨h.q 0 (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
    ⟨⟨h.q 1 (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩ ?_ ?_
    (oneAbove (by omega) (by omega) p (by omega) h.hs c) ?_⟩
  · intro z b;have :=h.cap z b.1.1;have d:=b.1.2;unfold D at d;omega
  · have d:=popDrop (Q:=duo a c P x y) (by omega : 4*a+2≤y) (by omega : y<4*a+n+1) q (by
      intro z b w;exact ⟨fun p=>⟨p.1.1,by have :=p.2;unfold D at this;omega⟩,fun p=>by
        exact ⟨⟨p.1,by unfold D;omega⟩,by unfold D;omega⟩⟩)
    have :=h.left;omega
  apply maxTwo (i:=x-3*a) (j:=x-3*a)
  intro z az b g
  by_cases e : z=x-3*a
  · exact .inl e
  exact False.elim (g ⟨⟨h.q _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩)

theorem Cloud.pairY (s : Bounds a c k n) (h : Cloud a c k n i j P)
    (r : 4*a+k+j<y) (v : y≤5*a) (q : P y) : Answer a c P (3*a+2) y := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.g;have :=h.u;have :=h.l
  refine h.reduce s (h.q 2 (by omega) (by omega)) (by omega) (by omega) (by omega)
    (by omega) ⟨q,by unfold D;omega⟩ ?_ ?_
  · rw [pop0 (by intro z l u b;exact b.1.2 (by unfold D;omega))]
  have :=popDrop (Q:=duo a c P (3*a+2) y) (by omega : 4*a+k+1≤y) (by omega : y<5*a+1) q (by
    intro z l u;exact ⟨fun b=>⟨b.1.1,by have :=b.2;unfold D at this;omega⟩,fun b=>by
      have :=h.cap _ b.1;exact ⟨⟨b.1,by unfold D;omega⟩,by unfold D;omega⟩⟩)
  have :=h.right;omega




theorem Cloud.center (s : Bounds a c k n) (h : Cloud a c k n i j P)
    (p : P x) (l : 3*a+1<x) (u : x≤4*a)
    (v : x≤3*a+n ∨ 3*a+k<x)
    (rem : 4*a-1≤x → pop (cut a c P x) (4*a+k+1) (5*a+1)%2=1 → ¬goodAt a c off P x) :
    ¬goodAt a c off P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.g;have :=h.u;have :=h.l
  let R:=cut a c P x
  have par : pop R (4*a+2) (4*a+n+1)%2=1 ∧ R (4*a+i) ∨ pop R (4*a+k+1) (5*a+1)%2=1 := by
    by_cases e : x≤3*a+j
    · right;rw [popEq (Q:=P)]
      · exact h.right
      intro z l u;exact and_iff_left_of_imp fun p=>by have :=h.cap _ p;unfold D;omega
    left;refine ⟨?_,⟨h.low,by unfold D;omega⟩⟩
    rw [popEq (Q:=P)]
    · exact h.left
    intro z l u;exact and_iff_left_of_imp fun p=>by have :=h.cap _ p;unfold D;omega
  by_cases b : pop R (4*a+2) (4*a+n+1)%2=0 ∨ pop R (4*a+k+1) (5*a+1)%2=0
  · apply h.exchange s p l u v;change pop R _ _ %2=0 ∧ pop R _ _ %2=1 ∨ pop R _ _ %2=1 ∧ pop R _ _ %2=0
    omega
  have d : pop R (4*a+2) (4*a+n+1)%2=1:=by omega
  have g : pop R (4*a+k+1) (5*a+1)%2=1:=by omega
  by_cases m : 4*a-1≤x
  · exact rem m g
  have r : 3*a+i<x := by
    by_cases w : 3*a+i<x
    · exact w
    rw [pop0 (by intro z l u p;have :=h.cap _ p.1;exact p.2 (by unfold D;omega))] at d
    omega
  have h' : Link a c k n i j R :=
    ⟨⟨h.f.toReady.keep s.toSize (by omega),fun _ l u=>⟨h.f.haveAt _ l u,by unfold D;omega⟩⟩,
     h.l,h.o,h.g,h.u,⟨h.low,by unfold D;omega⟩,fun p=>h.gap p.1,fun z p=>h.cap _ p.1⟩
  have hs : pop (CrestPass.hole a R) 1 (a+1)%2=0 := by
    unfold R;rw [←toggle (by omega) u p c];have :=h.hs;omega
  obtain ⟨y,q,w⟩:=h'.turn s hs d g (by unfold R cut D;rw [h.same];exact and_congr_right fun _=>by omega)
  exact fun b=>(recursion.mp b.2).2 ⟨y,q,w⟩

theorem Cloud.loss (s : Bounds a c k n) (h : Cloud a c k n i j P)
    (rem : ∀ x,P x → 4*a-1≤x → x≤4*a → pop (cut a c P x) (4*a+k+1) (5*a+1)%2=1 →
      ¬goodAt a c off P x) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=h.g;have :=h.u;have :=h.l
  refine recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,d⟩
  by_cases m : x≤3*a
  · exact allLow s h.f (h.q 0 (by omega) (by omega)) (h.q 1 (by omega) (by omega))
      (h.q _ (by omega) (by omega)) x m ⟨p,d⟩
  by_cases u : x=3*a+1
  · subst x;exact h.early ⟨p,d⟩
  rcases h.cap x p with v|v|v
  · by_cases w : x≤3*a+n ∨ 3*a+k<x
    · exact h.center s p (by omega) v w (fun l=>rem x p l v) ⟨p,d⟩
    exact (h.pairX s (by omega) (by omega) p (by omega) (by omega) h.low).reject ⟨p,d⟩
  · exact ((h.pairX s (by omega) (by omega) (h.q (n+1) (by omega) (by omega))
      v.1 v.2 p).flip (by unfold D;omega)).reject ⟨p,d⟩
  exact ((h.pairY s v.1 v.2 p).flip (by unfold D;omega)).reject ⟨p,d⟩

#print axioms Cloud.loss
end Solo
end
end Screen.Coast.GapPass
