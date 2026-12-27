import HSignal
namespace EvenH
open Interval Layers
open EvenBase (triple)
noncomputable section
variable {a c r d x y b i j l k t v z n : Nat} {P Q : Board}

abbrev Ready (a c d : Nat) := Front a c (deck a d) a

theorem initial (a c d) : Ready a c d (deck a d) := whole ..

theorem Ready.row (f : Ready a c d P) : Row a c d P := ⟨f.1,by intro; omega,f.2.2⟩

theorem Ready.ends (_g : Frame a c r d) (f : Ready a c d P) (l : a-3≤x) (h : x<a) :
    P x := f.2.1 x h (.inr l)

theorem Ready.bot (g : Frame a c r d) (f : Ready a c d P) : Layers.bot a P=d+3 := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven
  have z (i) (k : 1≤i) (u : i≤3) := f.ends g (x:=a-i) (by omega) (by omega)
  rw [endCount g f.row,bit1 (z _ (by omega) (by omega)),
    bit1 (z _ (by omega) (by omega)),bit1 (z _ (by omega) (by omega)),
    popfull (by intro y l h; exact f.2.1 y (by omega) (.inl h))]
  omega

theorem Ready.arc (g : Frame a c r d) (f : Ready a c d P) (l : a-3≤x) (h : x<a) :
    Arc a c d (cut a c P x) := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven
  have o := f.bot g
  have p := f.ends g l h
  have s := bd h p c
  have u (i) (k : 1≤i) (v : i≤3) : cut a c P x (a-i) ↔ a-i≠x := by
    rw [hkeep h (by omega),and_iff_right (f.ends g (by omega) (by omega))]
  refine ⟨next f.row x,?_,by omega,?_,?_,?_⟩
  · rw [u _ (by omega) (by omega),u _ (by omega) (by omega),u _ (by omega) (by omega)]
    omega
  · unfold triple
    rw [u _ (by omega) (by omega),u _ (by omega) (by omega),u _ (by omega) (by omega)]
    omega
  · intro j v
    exact (before (by omega)).mpr (f.2.1 j (by omega) (.inl v))
  intro z q k
  have := q.2; unfold D at this; omega

theorem endCut (g : Frame a c r d) (l : a-3≤x) (h : x<a) (v : j<a) :
    T a (cut a c P x) j ↔ T a P j ∧ j<x := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven
  unfold T cut
  rw [g.compare h v]
  exact and_congr_right fun _ => by omega

theorem endPair (g : Frame a c r d) (f : Ready a c d P) (l : a-3≤x) (h : x<a)
    (o : x%2=1) (u : i%2=1) (v : r+i<x)
    (leftB : ∀ j, j<i → T a P j) (rightB : ∀ j, r+i≤j → j<x → T a P j) :
    goodAt a c (triple a) (cut a c P x) i ∧ goodAt a c (triple a) (cut a c P i) x := by
  have := g.eq; have := g.len; have := g.width; have := g.four
  have := g.even; have := g.dEven
  have := g.par
  have p : goodAt a c (triple a) (cut a c P x) i := by
    rw [Arc.test g (Ready.arc g f l h) (by omega)]
    have le : left a (cut a c P x) i=i := by
      unfold left; rw [popfull (by
        intro j _ k; exact (endCut g l h (by omega)).mpr ⟨leftB _ k,by omega⟩)]
      omega
    have he : right a r (cut a c P x) i=x-(r+i) := by
      unfold right
      rw [EvenBase.truncate (v:=x) (by
        intro j b t; rw [endCut g l h t]
        exact ⟨fun q=>q.2,fun e=>⟨rightB _ b e,e⟩⟩)]
      omega
    refine ⟨⟨by omega,by omega⟩,0,x-1,⟨by omega,?_,by intro; omega⟩,
      ⟨by omega,by omega,?_,?_⟩,by omega⟩
    · exact (endCut g l h (by omega)).mpr ⟨leftB _ (by omega),by omega⟩
    · exact (endCut g l h (by omega)).mpr ⟨rightB _ (by omega) (by omega),by omega⟩
    intro j b w z; have := (endCut g l h w).mp z; omega
  exact ⟨p,⟨f.ends g l h,by unfold D; omega⟩,show Loss _ _ _ (duo _ _ P i x) from
    (swapped a c P x i) ▸ p.2⟩

#print axioms endPair

end
end EvenH
