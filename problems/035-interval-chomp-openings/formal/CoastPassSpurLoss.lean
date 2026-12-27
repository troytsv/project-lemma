import CoastPassSpur
namespace Screen.Coast.Narrow
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b s : Nat} {P Q W : Board}
set_option maxHeartbeats 3000000
set_option maxRecDepth 4000


namespace Shore
variable {l m u : Nat}


theorem Spur.bottom (s : Bounds a c k n) (h : Spur a c n i P) (l : 3*a<x)
    (u : x≤4*a) (d : x≤3*a+i ∨ 3*a+n<x) (p : P x) : ¬Loss a c off (cut a c P x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.l;have :=h.u;have :=h.e
  obtain ⟨y,q,b,t⟩ : ∃ y, P y ∧ (x≤3*a+i ∧ y=3*a+(n+1) ∨ 3*a+n<x ∧ y=3*a+2) ∧ x≠y := by
    rcases d with d|d
    · exact ⟨_,h.mid (n+1) (by omega) (by omega),by omega⟩
    exact ⟨_,h.q 2 (by omega),by omega⟩
  intro fail
  apply (recursion.mp fail).2
  refine ⟨y,⟨q,by unfold D;omega⟩,?_⟩
  refine bare s (CrestPass.kept s.toSize h.f (by omega) (by omega))
    ⟨⟨h.q 0 (by omega),by unfold D;omega⟩,by unfold D;omega⟩ ?_ ?_
    (two (by omega) u (by omega) (by omega) p q t h.d c) ?_
  · intro z v
    have :=h.cap _ v.1.1;have g:=v.1.2;have w:=v.2;unfold D at g w;omega
  · by_cases e : x=3*a+1
    · right
      exact iff_of_true
        ⟨⟨by rw [show 4*a=3*a+a by omega];exact h.mid _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
        ⟨⟨by rw [Nat.add_assoc];exact h.mid _ (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩
    exact .inl ⟨⟨h.q 1 (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  apply maxTwo (i:=x-3*a) (j:=y-3*a)
  intro z a b' r;apply Classical.byContradiction;intro no
  exact r ⟨⟨h.mid _ a (by omega),by unfold D;omega⟩,by unfold D;omega⟩

theorem Spur.finalPair (s : Bounds a c k n) (h : Spur a c n i P)
    (l : 4*a+i≤x) (u : x≤4*a+n) (p : P x) : Answer a c P x (5*a) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have :=h.l;have :=h.u;have :=h.e
  obtain ⟨keep,drop,_⟩:=Tandem.upperPair (a:=a) (by omega) (by omega) (by omega) (by omega) p h.tip (by omega) c
  refine ⟨p,⟨h.tip,by unfold D;omega⟩,xEven s (CrestPass.kept s.toSize h.f (by omega) (by omega))
    ((keep _ (by omega)).mpr (h.q 0 (by omega))) ((keep _ (by omega)).mpr (h.q 1 (by omega))) ?_ ?_ ?_ ?_⟩
  · intro z p;have :=h.cap _ p.1.1;have u:=p.2;unfold D at u;omega
  · have d:=popDrop (Q:=duo a c P x (5*a)) (by omega : 4*a+2≤x) (by omega : x<4*a+n+1) p (by
      intro z l u;rw [drop _ (by omega)];exact and_congr_right fun _=>by omega)
    have :=h.left;omega
  · rw [popEq (Q:=CrestPass.hole a P) (by intro z l u;unfold CrestPass.hole;rw [keep _ (by omega)])]
    exact h.d
  rw [pop0 (by intro z l u r;exact r ((keep _ (by omega)).mpr (h.mid _ l (by omega))))]
  omega

theorem Spur.loss (s : Bounds a c k n) (h : Spur a c n i P) : Loss a c off P := by
  induction t : pop P (3*a+i+1) (3*a+n+1) using Nat.strongRecOn generalizing P with
  | ind b ih =>
    have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
    have :=h.l;have :=h.u;have :=h.e
    refine recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,l⟩
    by_cases v : x≤3*a
    · exact allLow s h.f (h.q 0 (by omega)) (h.q 1 (by omega)) (h.mid _ (by omega) (by omega)) x v ⟨p,l⟩
    by_cases w : x≤4*a
    · by_cases d : x≤3*a+i ∨ 3*a+n<x
      · exact h.bottom s (by omega) w d p l
      obtain ⟨y,_,_,g,z,e⟩:=h.pair s (by omega) (by omega) p
      exact (recursion.mp l).2 ⟨y,g,ih _ (by rw [←t];exact e) z rfl⟩
    rcases h.cap x p with r|r|r
    · omega
    · exact (h.finalPair s r.1 r.2 p).reject ⟨p,l⟩
    subst x
    exact ((h.finalPair s (by omega) (by omega) h.first).flip (by unfold D;omega)).reject ⟨p,l⟩

#print axioms Spur.loss

end Shore
end
end Screen.Coast.Narrow
