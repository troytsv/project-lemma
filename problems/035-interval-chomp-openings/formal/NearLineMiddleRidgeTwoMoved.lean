import NearLineMiddleRidgeTwoPositive
namespace NearPass.Index.Cliff
open Interval NearRim Band Hall Anchor Anchor.Pen Two
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1600000


theorem Slide.hit (s : Size a c) 
    (tl : TwoRowsLaw a c) (ol : OriginLaw a c) (f : Slide a c t P R)
    (d : 0<y) (v : y≤t) :
    won a c (cut a c P (a+y)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.reg.low;have :=f.reg.high;have :=f.reg.even
  let Q := cut a c P (a+y)
  change won a c Q
  have p := f.get s (z:=a+y) (by omega) (by omega)
  have g := clip s d (by omega) p
  have := g.b; have := f.eb s
  have counts := g.counts' s
  have frame : Frame a c Q := f.toFrame.keep (by omega)
  have p0 : Q a := survives (f.get s (by omega) (by omega)) (by omega) (by omega)
  have c0 : Q (2*a) := survives f.origin (by omega) (by omega)
  have roof : ∀ z, Q z → z<3*a := fun z p => by have :=f.bound _ p.1;omega
  have b : above a Q%2=0 := by unfold Q; omega
  have last : ¬Q (2*a-1) := fun q => f.last s q.1
  by_cases m : T a P y%2=1
  · apply retStop s tl ol frame roof p0 c0 last b (by unfold Q; omega)
    intro i _ p j q; have := ((g.left _).mp p).2;have := ((g.right _).mp q).2;omega
  have n : T a P y%2=0 := by omega
  obtain ⟨r,⟨h,u,w,_,m'⟩,_⟩ := f.reg.toTrail.split d v (by rw [←f.sameT];exact n)
  have y3 : 2<y :=by omega
  have u := (f.eq _ (by omega)).mpr u
  by_cases o : V a c P y%2=1
  · by_cases e : y=2
    · omega
    exact clearToOdd s ol frame p0 c0 roof b last (by unfold Q;omega)
      (survives (f.get s (by omega) (by omega)) (by omega) (by omega))
      (survives (f.get s (by omega) (by omega)) (by omega) (by omega))
      (fun _ q => by have := ((g.right _).mp q).2;omega)
  have j : T a P (y-1)%2=1 := by
    unfold T at n ⊢
    rw [show 2*a+y=2*a+(y-1)+1 by omega,pop,ite_eq_left (show 2*a≤2*a+(y-1) by omega),bit1 u] at n
    omega
  have q := f.get s (z:=a+(y-1)) (by omega) (by omega)
  apply done (survives q (by omega) (by omega))
  change Loss a c off (duo a c P (a+y) (a+(y-1)))
  rw [swapped]
  refine f.returning s (by omega) (by omega) (by omega) (by omega) j (by omega) (by omega) ?_
  rw [swapped]
  have z : F a c (duo a c P (a+y) (a+(y-1)))=F a c Q := by
    apply fEq s
    intro i;apply and_congr_right;intro b
    exact ⟨And.left,fun p => ⟨p,by have := ((g.right i).mp ⟨b,p⟩).2;unfold D;omega⟩⟩
  rw [z]; unfold Q;omega


theorem Slide.terminal (s : Size a c) (f : Slide a c t P R) :
    won a c (cut a c P (a+k a c+t+1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.reg.low;have :=f.reg.high;have :=f.reg.even
  have eq : cut a c P (a+k a c+t+1)=cut a c R (a+k a c+t) := by
    funext z;apply propext
    by_cases j : z<a
    · unfold cut D
      have eq : P z ↔ R z :=⟨fun p=>f.reg.base _ j (f.field.1 _ p),fun p=>f.base _ j (f.reg.field.1 _ p)⟩
      rw [eq];apply and_congr_right;intro _;omega
    by_cases d : z<2*a
    · unfold cut D;rw [f.row _ (by omega) d,f.reg.row _ (by omega) d];omega
    unfold cut D;rw [f.eq _ (by omega)]
    apply and_congr_right;intro p;have :=f.bound _ ((f.eq z (by omega)).mpr p);omega
  rw [eq]
  exact fun h=>(recursion.mp (regular s (lowLaw s) (Table.highRule s) (Table.double s) (Table.origin s) f.reg)).2
    ⟨_,f.reg.toTrail.get s (by omega) (by omega),h⟩

theorem Slide.win (s : Size a c) (h : Slide a c t P R) : Loss a c off P := by
  apply Anchor.solve (fun Q=>∃ R, Slide a c t Q R) _ (show ∃ R, Slide a c t P R from ⟨R,h⟩)
  rintro Q ⟨R,f⟩
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.reg.low;have :=f.reg.high;have :=f.reg.even
  have h0 :=f.get s (z:=a) (by omega) (by omega)
  refine ⟨fun z p=>by have :=f.bound _ p;omega,
    LowC.aQuiet s (lowLaw s) (Table.highRule s) f.toFrame h0 (fun _ _ _ p=>False.elim (f.last s p)),?_⟩
  intro z l p
  by_cases v : 2*a<z
  · exact f.pos s p v
  by_cases b : z=2*a
  · subst z;exact .inl (f.noZero s (Table.double s))
  obtain ⟨y,rfl⟩:=Nat.exists_eq_add_of_le l
  have :=(f.row _ l (by omega)).mp p
  by_cases d : y=0
  · subst y
    have e : H a c Q t=1 :=popSingle (x:=a+k a c+t+1) (by omega) (by omega)
      ((f.row _ (by omega) (by omega)).mpr (by omega))
      (fun z l u p=>by have :=(f.row z (by omega) u).mp p;omega)
    exact .inl (oddZero s (lowLaw s) f.toFrame h0 (t:=t) (by omega) (by omega)
      (by unfold U;rw [popfull (fun _ l u=>f.get s l (by omega))];omega)
      (by omega) ⟨1,by omega,⟨survives (f.get s (by omega) (by omega)) (by omega) (by omega),
        fun i l p=>p.2 (.inl (by omega))⟩,rfl⟩)
  by_cases k' : y≤t
  · exact .inl (f.hit s (Table.double s) (Table.origin s) (by omega) k')
  by_cases j : y<k a c+t
  · apply Or.inl
    apply done (survives (f.get (z:=a+t) s (by omega) (by omega)) (by omega) (by omega))
    change Loss a c off (duo a c Q (a+y) (a+t))
    rw [swapped]
    refine f.returning s (by omega) (by omega) (by omega) j (by rw [f.sameT];exact f.reg.toTrail.ec)
      (.inl rfl) (by omega) ?_
    unfold F;rw [pop0 (by intro z l u p;have :=f.bound _ p.1.1;have :=p.1.2;unfold D at this;omega)]
  rw [show a+y=a+k a c+t+1 by omega];exact .inl (f.terminal s)

#print axioms Slide.win
end
end NearPass.Index.Cliff
