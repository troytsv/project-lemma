import CrestPassDark3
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


theorem after3 (s : Bounds a c k m) (h : Rail a c k P)
    (d : hs a P%2=1) (p : ys a k P%2=1)
    (q : ¬P (3*a+3)) (l : 4*a+k<x) (v : P x) :
    Shelf3 a c k m (duo a c P (3*a+1) x) := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  have u : x<5*a := by have :=h.top _ v (by omega);omega
  refine ⟨kept s.toSize h.f (by omega) (by omega),
    ⟨⟨h.q0,by unfold D;omega⟩,by unfold D;omega⟩,fun r=>r.1.2 (.inl rfl),
    fun r=>q r.1.1,fun j l u=>⟨⟨h.mid s p _ l u,by unfold D;omega⟩,by unfold D;omega⟩,?_,?_,?_⟩
  · intro y t e;have :=h.top _ t.1.1 e;have z:=t.1.2;unfold D at z;omega
  · unfold duo;rw [extra (by omega),h.holes s (by omega) (by omega) h.q1];omega
  have f : ¬P (4*a+k+1) := fun p=>q (h.link s p (by omega) (by omega)
    (by omega) (by omega) (by omega) (by omega))
  have t:=popDrop (Q:=duo a c P (3*a+1) x) (by omega : 4*a+k+1≤x) u v (by
    intro i l r;rw [duo_eq];apply and_congr_right;intro p
    have : i≠4*a+k+1 := fun r=>f (r ▸ p)
    unfold Gone D;omega)
  unfold ys at p ⊢;omega


theorem fall (s : Bounds a c k m) (g : EvenY a c k m) (t : Last a c k m)
    (u : Last3 a c k m) (h : Rail a c k P) (d : hs a P%2=1)
    (v : ys a k P%2=1) (q : ¬P (3*a+3)) (z : Night a k m P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w
  have mid:=h.mid s v
  have pair (x) (p : P x) (l : 4*a+k<x) : Answer a c P (3*a+1) x := by
    have f:=after3 s h d v q l p
    have w : x<5*a:=by have :=h.top _ p (by omega);omega
    have j : x≠4*a+k+1 := by
      intro e;subst x;exact q (h.link s p (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega))
    exact ⟨h.q1,⟨p,by unfold D;omega⟩,dark3 s u f (fun p=>z p.1.1)⟩
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,b⟩
  by_cases l : x≤3*a
  · exact Narrow.allLow s h.f h.q0 h.q1 (mid _ (by omega) (by omega)) _ l ⟨p,b⟩
  by_cases w : 4*a≤x
  · rcases h.top _ p w with rfl|⟨a',w⟩
    · exact stepOff s g h d mid ⟨3,by omega,by omega,q⟩ ⟨p,b⟩
    exact ((pair _ p a').flip (by unfold D;omega)).reject ⟨p,b⟩
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega : 3*a≤x)
  by_cases a' : i=1
  · subst i
    unfold ys at v
    obtain ⟨y,l,u,p'⟩:=popPoint (P:=P) (l:=4*a+k+1) (r:=5*a) (by omega)
    exact (pair _ p' (by omega)).reject ⟨p,b⟩
  by_cases j : ys a k (cut a c P (3*a+i))%2=0
  · exact (aimAny s g h d mid ⟨3,by omega,by omega,q⟩ (by omega) (by omega) p j).reject ⟨p,b⟩
  let R:=cut a c P (3*a+i)
  have rail:=h.trim s (by omega : 3*a+2≤3*a+i) (by omega) (.inl (by omega))
  have par : hs a R%2=0 := by unfold R;rw [dual s p (by omega) (by omega)];omega
  by_cases e : R (3*a+2)
  · have parity : ys a k (cut a c R (3*a+2))=ys a k R := by
      apply popEq;intro y l u;apply and_iff_left_of_imp;intro p'
      apply Classical.byContradiction;intro d
      exact q (h.link s p'.1 (by omega) u (by omega) (by omega) (by omega) (by unfold D at d;omega))
    refine (Interval.recursion.mp b).2 ⟨_,e,Odd.loss s g t
      ⟨rail.trim s (by omega) (by omega) (.inl (by omega)),fun p=>p.2 (.inl rfl),?_,?_⟩ (fun p=>z p.1.1)⟩
    · rw [dual s e (by omega) (by omega)];omega
    rw [parity];unfold R;omega
  obtain ⟨j,q,r⟩:=bounce s rail par (by omega) e
  refine (Interval.recursion.mp b).2 ⟨_,q,?_⟩
  rcases r with r|⟨r,_⟩
  · exact r
  exact r.loss s g t (fun p=>z p.1.1)

#print axioms fall
end Dawn

end
end Screen.DuoPass.FifthHigh
