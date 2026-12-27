import HYShape
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

def calm (a r d : Nat) (P : Board) := ∀ i, i<d → ¬signal a r P i
def safe (a c r : Nat) (P : Board) :=
  ¬T a P (a-3) ∨ high a r P%2=1 ∨ left a P (c-4)%2=0 ∨ T a P (c-2)
def soft (a c r d : Nat) (P : Board) :=
  bs a P 0 a%2=0 ∧ cs a P 0 a%2=0 ∧ calm a r d P ∧ safe a c r P

theorem splitB (g : Frame a c r d) : bs a P 0 a = low a r P+high a r P :=
  Gap.add (T a P) (Nat.zero_le _) g.wide

theorem shortPair (g : Frame a c r d) (s : YField a c r d P) (q : pair a r P i) :
    i≤c-4 := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  have e := q.2; unfold right at e
  obtain ⟨j,l,h,p⟩ := popPoint (show pop (T a P) (r+i) a≠0 by omega)
  have := s.lid j h p
  omega

theorem firstLt (q : pair a r P i) (h : first a r P b) : b<i := by
  have u := q.1; unfold left at u
  obtain ⟨j,_,k,t⟩ := popPoint (show pop (T a P) 0 i≠0 by omega)
  have := h.le t; omega

theorem sameB (g : Frame a c r d) (s : calm a r d P)
    (e : ∀ j, j<a → (T a Q j ↔ T a P j)) : calm a r d Q := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  rintro i u ⟨p,b,j,l,h,v⟩
  apply s i u
  refine ⟨?_,b,j,⟨l.1,(e b (by have := l.1; omega)).mp l.2.1,?_⟩,
    ⟨h.1,h.2.1,(e _ h.2.1).mp h.2.2.1,?_⟩,v⟩
  · unfold pair left right at *
    rw [popEq (P:=T a Q) (Q:=T a P) (fun z _ k=>e _ (by omega)),
      popEq (P:=T a Q) (Q:=T a P) (fun z _ k=>e _ k)] at p
    exact p
  · exact fun z k t=>l.2.2 z k ((e z (by have := l.1; omega)).mpr t)
  exact fun z k b t=>h.2.2.2 z k b ((e z b).mpr t)

theorem quietB (g : Frame a c r d) (s : calm a r d P) (u : x<a)
    (p : pair a r (cut a c P (a+x)) i) (h : i<d)
    (l : i≤x) (k : x<r+i) : ¬signal a r (cut a c P (a+x)) i := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  rintro ⟨_,b,j,f,m,t⟩
  have v := firstLt p f
  have w : x<j := by
    have e := p.2; unfold right at e
    obtain ⟨y,v',k',p'⟩ := popPoint (show pop (T a (cut a c P (a+x))) (r+i) a≠0 by omega)
    exact Nat.lt_of_lt_of_le (by omega : x<y) (Nat.le_of_not_gt fun h'=>m.2.2.2 _ h' k' p')
  apply s i h
  refine ⟨?_,b,j,⟨f.1,f.2.1.1,?_⟩,⟨m.1,m.2.1,m.2.2.1.1,?_⟩,t⟩
  · have same (z) (q : z<a) (n : z≠x) :
        T a P z ↔ T a (cut a c P (a+x)) z := by
      rw [topMove u q,and_iff_left n]
    unfold pair left right
    rw [popEq (Q:=T a (cut a c P (a+x))) (fun z _ q => same z (by omega) (by omega)),
      popEq (Q:=T a (cut a c P (a+x))) (fun z v q => same z q (by omega))]
    exact p
  · exact fun z i' k'=>f.2.2 z i' ((topMove u (by omega)).mpr ⟨k',by omega⟩)
  exact fun z i' h' k'=>m.2.2.2 z i' h' ((topMove u h').mpr ⟨k',by omega⟩)

theorem yEnd (g : Frame a c r d) (s : YField a c r d P) (p : T a P (a-3)) :
    topEnd a r P (a-3) ∧ right a r P (c-4)=1 := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven; have := g.par
  refine ⟨⟨by omega,by omega,p,?_⟩,popSingle (by omega) (by omega) p ?_⟩
  · intro z h u q; have := s.lid z u q; omega
  intro z h u q; have := s.lid z u q; omega

end
end EvenH
