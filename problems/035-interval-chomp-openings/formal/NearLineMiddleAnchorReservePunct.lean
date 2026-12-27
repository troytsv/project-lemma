import NearLineMiddleAnchorReserveMate
namespace NearPass.Anchor.Reserve
open Interval NearRim Band Hall Switch
noncomputable section
variable {a c x y i j l r z p h b t w u v m e q d : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Panel.evenCMove (s : Size a c) (pl : ProtectedLaw a c) (f : Panel a c r P) (par : r%2=1)
    (l : 0<i) (d : i<r) (e : i%2=0) :
    won a c (cut a c P (2*a+i)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.top
  let b := a+2*(c-1)
  have be : b=a+2*(c-1):=rfl
  have q := f.high.high (z:=b) s (by omega) (by omega)
  have n : above a (duo a c P (2*a+i) b)+1=above a P :=
    popDrop (by omega) (by omega) q (fun z l v => by
      rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
  have := f.count s
  have top : ∀ z,duo a c P (2*a+i) b z → z<2*a+r := by
    intro z p
    have := f.roof z p.1.1;have g := p.2;unfold D at g
    by_cases w : z<2*a
    · omega
    obtain ⟨j,rfl⟩ := Nat.exists_eq_add_of_le (show 2*a≤z by omega)
    have := (f.lowC s _ (by omega)).mp p.1.1;omega
  apply Hall.done (survives q (by omega) (by omega))
  change Loss a c off (duo a c P (2*a+i) b)
  refine pl.even (r:=i) (duoFrame f.toFrame (by omega) (by omega))
    (fun z p=>by have :=top _ p;omega) l (by omega) e
    (fun j u=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr ((f.lowC s _ (by omega)).mpr (by omega)))
    (fun p=>p.1.2 (.inl rfl)) ?_ (by omega)
    (fun _=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.high.high s (by omega) (by omega))) ?_
  · have p := (f.lowC s i (by omega)).mpr d
    have o : pop (duo a c P (2*a+i) b) (2*a) (2*a+r)+1=pop P (2*a) (2*a+r) :=
      popDrop (by omega) (by omega) p (fun z l v=>by
        rw [duoBefore (by omega) (by omega)];exact and_congr_right (fun _=>by omega))
    rw [popfull (fun z d v=>(f.row _ d (by omega)).mpr v)] at o
    unfold T
    rw [Gap.add _ (j:=2*a+r) (by omega) (by omega),
      pop0 (l:=2*a+r) (by intro z j v p;have :=top _ p;omega)]
    omega
  obtain ⟨g,m⟩:=f.mate s par d e
  refine ⟨g,?_⟩
  intro j l v p o
  obtain ⟨t,u,w,d,b⟩:=m j l v p.1.1 o
  exact ⟨t,u,w,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr d,fun k l v p=>b k l v p.1.1⟩

open NearPass.Anchor.Gap

theorem lastAt (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    (n : Node a c l v P) (gap : ∀ i,i<c-2 → (P (2*a+i) ↔ i<r ∧ i≠l))
    (u : l<r) (t : r%2=1) (s' : r≤c-3) (start : l<w) (up : w≤c-2)
    (low : U a P w%2=0) (high : H a c P w%2=0) (hole : w=l+1 ∨ r<w) :
    won a c (cut a c P (2*a-1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := n.odd
  apply returnArc s ll hl tl ol n.toFrame n.roof n.odd n.top start up n.eb (n.last s)
    (fun i u=>n.row i (.inl u)) low high ((gap (l+1) (by omega)).mpr (by omega))
    (by omega) (by omega) n.c0 n.front (by omega) n.hole (.inl rfl)
  · rcases hole with z|z
    · exact .inl z.symm
    exact .inr (.inr (.inr (fun p=>by have := ((gap _ (by omega)).mp p).1;omega)))
  refine ⟨2*a+r,by omega,by omega,by omega,?_,fun p=>by have := (gap r (by omega)).mp p.1.1;omega,?_⟩
  · intro i b u t;rw [duoBefore (by omega) (by omega),duoBefore (by omega) (by omega)]
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤i by omega)
    rw [Nat.add_assoc,gap _ (by omega),gap _ (by omega)];omega
  rw [Nat.add_assoc]
  intro i b u o;rw [duoSame (by omega) (by omega) (by omega) (by omega),
    duoSame (by omega) (by omega) (by omega) (by omega)]
  by_cases j : i<2*a+(c-2)
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤i by omega)
    rw [Nat.add_assoc,gap _ (by omega),gap _ (by omega)];omega
  exact n.extra _ (by omega) u (by omega)
theorem Panel.ranks (s : Size a c) (f : Panel a c r P) (o : r%2=1) :
    pairs P (a+1) (a+(c-3)) ∨ ∃ w,r<w ∧ w≤c-3 ∧ w%2=1 ∧ U a P w%2=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.pos;have := f.top
  by_cases d : ∃ w,r<w ∧ w≤c-3 ∧ w%2=1 ∧ U a P w%2=0
  · exact .inr d
  have g : ∀ j,j≤c-3 → j%2=1 → U a P j%2=1 := by
    intro j u e
    by_cases m : j≤r
    · rw [f.front m,e]
    have n : U a P j%2≠0 := fun t=>d ⟨j,by omega,u,e,t⟩
    omega
  left
  intro z l u e
  obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
  have h:=g j (by omega) (by omega)
  have k:=g (j+1+1) (by omega) (by omega)
  rw [Nat.add_assoc]
  by_cases m : P (a+j) <;> by_cases n : P (a+(j+1))
  · exact iff_of_true m n
  · have :=stepP m;have :=stepN n;omega
  · have :=stepN m;have :=stepP n;omega
  exact iff_of_false m n
end
end NearPass.Anchor.Reserve
