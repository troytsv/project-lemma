import EdgeEndsQ
namespace EdgeEnds
open Interval Rim EdgePass
noncomputable section
variable {a c x y t m : Nat} {P Q : Board} {I : Mark}

theorem decreaseQ (s : Size a c) (b : normal (back a P)) :
    ∃ y, a-3≤y ∧ y<a+2 ∧ P y ∧ code1 (back a (cut a c P y)) := by
  have := s.width; have := s.offset
  have w : ∃ j, j<5 ∧ occurs (back a P) j ∧ code1 (back a P-2^j) := by
    rcases b with (h|h)|h|h <;> rw [h]
    · exact ⟨3,by decide⟩
    · exact ⟨3,by decide⟩
    · exact ⟨3,by decide⟩
    · exact ⟨4,by decide⟩
  obtain ⟨j,l,f,g⟩ := w
  have p := (hasQ s j (by omega)).mpr f
  refine ⟨a-3+j,by omega,by omega,p,?_⟩
  rwa [eraseOne s j l p]

structure Seven (a c : Nat) (P : Board) : Prop where
  shut : Shut a c P
  clear : Clear a c P
  f : front P=7
  n : N c P%2=0
  o : O a c P%2=1
  choice : (normal (back a P) ∧ Z a c P%2=0) ∨ (twoBit (back a P) ∧ Z a c P%2=1)

theorem sevenA (s : Size a c) (v : Seven a c P) (l : 3≤x) (r : x<c+1) (p : P x) :
    Return a c (Seven a c) (cut a c P x) := by
  have := s.width; have := s.offset
  obtain ⟨u,d,f,n,o,b⟩ := v
  have h := nStep s l r p
  have e : O a c (cut a c P x)=O a c P := cPop (by omega) (by omega)
  have g := (frontEq s (P:=P) (show 2<x by omega)).trans f
  have q := backEq (P:=P) s (show 2<x by omega) (by omega)
  rcases b with ⟨b,_⟩|⟨b,_⟩
  · by_cases k : Z a c (cut a c P x)%2=0
    · exact .inl (.inr ⟨by have := countF g; omega,k⟩)
    obtain ⟨y,i,j,w,z⟩ := vanish s (u.after s x) (by omega)
      (by rw [q]; rcases b with (h|h)|h|h <;> omega)
    have m := nStep s i j w
    refine .inr ⟨_,w,.inl ⟨(u.after s x).after s y,(d.after x).after y,
      (frontEq s (by omega)).trans g,by omega,?_,.inl ⟨?_,by rw [z]⟩⟩⟩
    · rw [show O a c (cut a c (cut a c P x) y)=O a c (cut a c P x) from
        cPop (by omega) (by omega)]; omega
    rwa [backEq s (by omega) (by omega),q]
  exact .inr ⟨_,onF g,.inr (clearTerminal s (d.after x) g (by omega)
    (.inr ⟨q.symm ▸ b,by omega⟩) (by rw [q]; unfold twoBit at b; omega))⟩

theorem sevenO (s : Size a c) (w : Strips a c) (v : Seven a c P) (l : c+1≤x)
    (r : x<a+4-2*c) (p : P x) : Return a c (Seven a c) (cut a c P x) := by
  have := s.width; have := s.offset
  obtain ⟨u,d,f,n,o,b⟩ := v
  have h : N c (cut a c P x)=N c P := cPop (by omega) (by omega)
  have e : O a c (cut a c P x)+1=O a c P := dPop (by omega) l r p
  have z : Z a c (cut a c P x)=Z a c P := cPop (by omega) (by omega)
  have g := (frontEq s (P:=P) (show 2<x by omega)).trans f
  have q := backEq (P:=P) s (show 2<x by omega) (by omega)
  rcases b with ⟨b,k⟩|⟨b,k⟩
  · obtain ⟨y,i,j,t,m⟩ := decreaseQ s (P:=cut a c P x) (by rwa [q])
    refine .inr ⟨_,t,.inr (w.one ((u.after s x).after s y) ((frontEq s (by omega)).trans g)
      ((d.after x).after y) ?_ ?_ m ?_)⟩
    · rw [show N c (cut a c (cut a c P x) y)=N c (cut a c P x) from cPop (by omega) (by omega)]; omega
    · rw [stayO s i]; omega
    rw [show Z a c (cut a c (cut a c P x) y)=Z a c (cut a c P x) from cPop (by omega) (by omega)]; omega
  obtain ⟨y,i,j,t⟩ := popPoint (show Z a c (cut a c P x)≠0 by omega)
  have nt : y≠a+2 := fun eq => night s (P:=P) (by unfold twoBit at b; omega) (eq ▸ t.1)
  have lz : Z a c (cut a c (cut a c P x) y)+1=Z a c (cut a c P x) := dPop (by omega) i j t
  refine .inr ⟨_,t,.inr (w.one ((u.after s x).after s y) ((frontEq s (by omega)).trans g)
    ((d.after x).after y) ?_ ?_ ?_ (by omega))⟩
  · rw [show N c (cut a c (cut a c P x) y)=N c (cut a c P x) from cPop (by omega) (by omega)]; omega
  · rw [stayO s (by omega)]; omega
  rw [backEq s (by omega) (by omega),q]; exact .inr (.inr (.inr b))

theorem sevenQ (s : Size a c) (w : Strips a c) (v : Seven a c P) (l : a-3≤x)
    (r : x<a+2) (p : P x) : Return a c (Seven a c) (cut a c P x) := by
  have := s.width; have := s.offset
  obtain ⟨u,d,f,n,o,b⟩ := v
  have h : N c (cut a c P x)=N c P := cPop (by omega) (by omega)
  have e := stayO (P:=P) s l
  have z : Z a c (cut a c P x)=Z a c P := cPop (by omega) (by omega)
  have g := (frontEq s (P:=P) (show 2<x by omega)).trans f
  by_cases m : Five.small 7 (back a (cut a c P x))
  · have q := moveQ s l r p m
    rcases b with ⟨b,k⟩|⟨b,k⟩
    · obtain ⟨y,i,j,t⟩ := popPoint (show O a c (cut a c P x)≠0 by omega)
      have eo : O a c (cut a c (cut a c P x) y)+1=O a c (cut a c P x) := dPop (by omega) i j t
      refine .inr ⟨_,t,.inr (w.one ((u.after s x).after s y) ((frontEq s (by omega)).trans g)
        ((d.after x).after y) ?_ (by omega) ?_ ?_)⟩
      · rw [show N c (cut a c (cut a c P x) y)=N c (cut a c P x) from cPop (by omega) (by omega)]; omega
      · rw [backEq s (by omega) (by omega)]; exact q.1 b
      rw [show Z a c (cut a c (cut a c P x) y)=Z a c (cut a c P x) from cPop (by omega) (by omega)]; omega
    obtain ⟨y,i,j,t⟩ := popPoint (show Z a c (cut a c P x)≠0 by omega)
    have nt : y≠a+2 := fun eq => night s (P:=P) (by unfold twoBit at b; omega) (eq ▸ t.1)
    have lz : Z a c (cut a c (cut a c P x) y)+1=Z a c (cut a c P x) := dPop (by omega) i j t
    refine .inr ⟨_,t,.inl ⟨(u.after s x).after s y,(d.after x).after y,
      (frontEq s (by omega)).trans g,?_,?_,.inl ⟨?_,by omega⟩⟩⟩
    · rw [show N c (cut a c (cut a c P x) y)=N c (cut a c P x) from cPop (by omega) (by omega)]; omega
    · rw [stayO s (by omega)]; omega
    rw [backEq s (by omega) (by omega)]; exact q.2 b
  exact .inl (.inl (by rwa [g]))

theorem sevenZ (s : Size a c) (w : Strips a c) (v : Seven a c P) (l : a+2≤x)
    (r : x<a+c+1) (p : P x) : Return a c (Seven a c) (cut a c P x) := by
  have := s.width; have := s.offset
  obtain ⟨u,d,f,n,o,b⟩ := v
  have qlt : back a P<32 := by unfold normal smallBit twoBit at b; omega
  have nt : x≠a+2 := fun eq => night s qlt (eq ▸ p)
  have h : N c (cut a c P x)=N c P := cPop (by omega) (by omega)
  have e := stayO (P:=P) s (show a-3≤x by omega)
  have z : Z a c (cut a c P x)+1=Z a c P := dPop (by omega) l r p
  have g := (frontEq s (P:=P) (show 2<x by omega)).trans f
  have q := backEq (P:=P) s (show 2<x by omega) (by omega)
  rcases b with ⟨b,k⟩|⟨b,k⟩
  · obtain ⟨y,i,j,t⟩ := popPoint (show Z a c (cut a c P x)≠0 by omega)
    have ne : y≠a+2 := fun eq => night s qlt (eq ▸ t.1)
    have lz : Z a c (cut a c (cut a c P x) y)+1=Z a c (cut a c P x) := dPop (by omega) i j t
    refine .inr ⟨_,t,.inl ⟨(u.after s x).after s y,(d.after x).after y,
      (frontEq s (by omega)).trans g,?_,?_,.inl ⟨?_,by omega⟩⟩⟩
    · rw [show N c (cut a c (cut a c P x) y)=N c (cut a c P x) from cPop (by omega) (by omega)]; omega
    · rw [stayO s (by omega)]; omega
    rwa [backEq s (by omega) (by omega),q]
  obtain ⟨y,i,j,t⟩ := popPoint (show O a c (cut a c P x)≠0 by omega)
  have eo : O a c (cut a c (cut a c P x) y)+1=O a c (cut a c P x) := dPop (by omega) i j t
  refine .inr ⟨_,t,.inr (w.one ((u.after s x).after s y) ((frontEq s (by omega)).trans g)
    ((d.after x).after y) ?_ (by omega) ?_ ?_)⟩
  · rw [show N c (cut a c (cut a c P x) y)=N c (cut a c P x) from cPop (by omega) (by omega)]; omega
  · rw [backEq s (by omega) (by omega),q]; exact .inr (.inr (.inr b))
  rw [show Z a c (cut a c (cut a c P x) y)=Z a c (cut a c P x) from cPop (by omega) (by omega)]; omega

theorem seven (s : Size a c) (w : Strips a c) (v : Seven a c P) : Good a c P := by
  have := s.width; have := s.offset
  refine strategy (Seven a c) ?_ ⟨a+c+1,fun x p => by have h := v.clear _ p; unfold plain at h; omega⟩ v
  intro Q q
  have h := q.choice; have n := q.n; have f := countF q.f
  constructor
  · rintro (j|⟨m,_⟩)
    · rw [q.f] at j
      rcases h with ⟨(b|b)|b|b,_⟩|⟨b|b|b,_⟩ <;> rw [b] at j <;> exact j (by decide)
    omega
  intro x p
  have k := q.clear _ p; unfold plain at k
  by_cases i : x≤2
  · exact lowTip s i p (by omega)
  by_cases j : x<c+1
  · exact sevenA s q (by omega) j p
  by_cases m : x<a+4-2*c
  · exact sevenO s w q (by omega) m p
  by_cases t : x<a+2
  · exact sevenQ s w q (by omega) t p
  exact sevenZ s w q (by omega) (by omega) p

#print axioms seven
end
end EdgeEnds
