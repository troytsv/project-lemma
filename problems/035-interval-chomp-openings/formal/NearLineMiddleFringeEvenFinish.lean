import NearLineMiddleFringeEven
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500


theorem EvenStop.loss (s : Size a c) (u : EvenStop a c r l P) : Loss a c off P := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd;have :=u.lt;have :=u.even
  have bound (z) (p:P z) : z<2*a+k a c :=by
    by_cases h:2*a≤z
    · exact ((u.col _ h).mp p).1
    omega
  have eb:=u.eb s
  have h (i) (b:i<c-2) := (u.row (a+i) (by omega) (by omega)).mpr (show a+i≠a+k a c by omega)
  have free : AFree a c P := by
    apply LowC.lowQuiet s (lowLaw s) (Table.highRule s) u.toFrame
      ((u.row _ (by omega) (by omega)).mpr (by omega))
      (fun _=>(u.row _ (by omega) (by omega)).mpr (by omega))
    unfold U;rw [popfull (by intro z b d;rw [u.row _ b (by omega)];omega)];omega
  apply recursion.mpr;refine ⟨id,?_⟩
  rintro ⟨i,p,w⟩
  by_cases a':i<a
  · exact free i a' ⟨p,w⟩
  by_cases c':2*a≤i
  · have n : T a P a%2=0 := by
      have e:= u.ct s (t:=k a c) (by omega) (by omega)
      unfold T at *
      rw [NearRim.popAdd _ (j:=2*a+k a c) (by omega) (by omega),
        pop0 (l:=2*a+k a c) (by intro z h j p;have :=bound _ p;omega)]
      omega
    exact LowC.nearPair s (common s).hall u.toFrame (fun z q=>.inl (bound z q)) eb n c'
      (by have :=bound _ p;omega) p ((u.col _ (by omega)).mpr (by omega)) w
  by_cases d:a+(c-2)≤i
  · exact u.high s d (by omega) p w
  let Q : Board := fun z=>P z ∧ z<2*a+(c-2)
  have f : Frame a c Q :=by
    refine ⟨⟨fun _ p=>u.field.1 _ p.1,by intro z l;omega,?_⟩,
      fun j v p=>⟨u.base j v p,by omega⟩⟩
    intro y q x b d;exact ⟨u.field.2.2 y q.1 x b d,by have :=q.2;unfold D at d;omega⟩
  have eq : cut a c Q i=cut a c P i :=by
    funext z;apply propext
    exact ⟨fun t=>⟨t.1.1,t.2⟩,fun t=>⟨⟨t.1,by have :=bound _ t.1;unfold cut D at t;omega⟩,t.2⟩⟩
  have y : T a Q a%2=0 :=by
    have n:=u.ct s (t:=c-2) (by omega) (by omega)
    have t : T a Q (c-2)=T a P (c-2) := popEq (fun _ _ b=>and_iff_left b)
    unfold T at *
    rw [NearRim.popAdd _ (j:=2*a+(c-2)) (by omega) (by omega),
      pop0 (l:=2*a+(c-2)) (by intro z b j p;have :=p.2;omega)]
    omega
  have g : Loss a c off Q := by
    refine (Table.prot s).even (r:=r) f (fun _ q=>q.2) (by omega) (by omega) u.even
      (fun j _=>⟨(u.col _ (by omega)).mpr (by omega),by omega⟩)
      (fun q=>((u.col _ (by omega)).mp q.1).2.1 rfl) y ?_
      (fun _=>⟨(u.row _ (by omega) (by omega)).mpr (by omega),by omega⟩) ?_
    · have t:above a Q=above a P := popEq (fun _ _ b=>and_iff_left (by omega))
      omega
    refine ⟨fun i=>i-1,?_⟩
    intro i b d _ o;dsimp only
    exact ⟨by omega,by omega,by omega,⟨h _ (by omega),by omega⟩,by intros;omega⟩
  exact (recursion.mp g).2 ⟨i,⟨p,by omega⟩,eq.symm ▸ w⟩

#print axioms EvenStop.loss

end
end NearPass.Index
