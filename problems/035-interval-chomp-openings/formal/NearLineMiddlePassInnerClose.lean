import NearLineMiddlePassInnerPoke
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500



theorem OddC.returnC (s : Size a c) (u : OddC a c l h P)
    (b : 2*a+k a c+l<i) (r : i+1<3*a-5) (p : P i) (q : P (i+1)) (e : i%2=0) :
    OddC a c l (min h (i-(2*a+k a c))) (duo a c P i (i+1)) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  have :=u.near;have :=u.top;have :=u.even
  let Q:=duo a c P i (i+1)
  have blk : pairs P (2*a+k a c) (3*a-5) := by
    intro z j t w
    by_cases g:z<2*a+k a c+h
    · exact iff_of_true (u.head _ j g) (u.head _ (by omega) (by omega))
    exact u.rest _ (by omega) t (by omega)
  have g : pairs Q (2*a+k a c) (3*a-5) := blk.drop (by omega)
    (fun _ _ _=>duoBefore (by omega) (by omega)) (by omega)
  refine ⟨u.onC s p q (by omega) (by omega) (by omega) (by omega) (by omega),by omega,
    by omega,by omega,?_,g.sub (by omega) (by omega) (by omega),fun h=>u.stop h.1.1,
    fun _ j t=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.lower _ j t),?_⟩
  · intro z j t
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.head _ j (by omega))
  intro z j
  rw [duoEq,u.upper _ j];unfold D;omega

theorem oddCLaw (s : Size a c) (sw : Hinge.GuardedLaw a c)
    (nl : NotchLaw a c) (bl : BarsLaw a c) (f : OddC a c l h P) : Loss a c off P := by
  have ev : EvenCLaw a c :=evenCLaw s sw nl bl
  refine Anchor.solve (fun P=>∃ h,OddC a c l h P) ?_ ⟨h,f⟩
  rintro P ⟨h,u⟩
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  have :=u.near;have :=u.top;have :=u.even
  refine ⟨fun _ h=>by have :=u.limit _ h;omega,u.free s,?_⟩
  intro z j p
  by_cases v:z<2*a
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le j
    exact .inl (u.allB s sw nl bl (.inr ⟨h,u⟩) (by omega))
  by_cases t:z<3*a
  · by_cases v:won a c (cut a c P z)
    · exact .inl v
    obtain ⟨n,b,_⟩:=u.noHighC s p (by omega) t v
    have : z≠3*a-5:=fun w=>u.stop (w ▸ p)
    have blk : pairs P (2*a+k a c+(l+1)) (3*a-5) := by
      intro x j v e
      by_cases w:x<2*a+k a c+h
      · exact iff_of_true (u.head _ (by omega) w) (u.head _ (by omega) (by omega))
      exact u.rest _ (by omega) v (by omega)
    obtain ⟨i,d,r,o,q,w,g⟩:=blk.mate p (by omega) (by omega) (by omega)
    exact Anchor.again q w (by omega) (by omega) (by omega) g ⟨_,u.returnC s (by omega) r q w (by omega)⟩
  have m:=u.limit _ p
  by_cases g:3*a+k a c+l≤z
  · have y:=(u.high s ev p g).1;exact .inl (done y.1 y.2)
  by_cases e:z=3*a+1
  · subst z
    have y:=(u.high s ev ((u.upper _ (Nat.le_refl _)).mpr (by omega)) (Nat.le_refl _)).2
    exact .inl (done y.1 y.2)
  have nz : z≠3*a := fun e=>u.empty (e ▸ p)
  exact .inl (u.poke s sw (w:=2*((z-3*a)/2)) (by omega) (by omega) (by omega) (by omega))

theorem spurLaw (s : Size a c) (sw : Hinge.GuardedLaw a c)
    (nl : NotchLaw a c) (bl : BarsLaw a c) : SpurLaw a c := by
  intro P l u
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  apply oddCLaw s sw nl bl (h:=c-6) (l:=l)
  have hy : 2*a+k a c+(c-6)=3*a-5 := by omega
  refine ⟨⟨u.toFrame,u.lo,u.odd,u.hi,u.row,?_,?_,?_,?_,?_,?_,?_⟩,by omega,by omega,by omega,
      ?_,?_,?_,?_,?_⟩
  · intro z j v;rw [u.cols _ j (by omega)];omega
  · rw [u.cols _ (by omega) (by omega)];omega
  · intro z b r;rw [u.cols _ (by omega) r];omega
  · rw [Gap.add _ (j:=3*a-5) (by omega) (by omega),
      popfull (r:=3*a-5) (by intro z j t;rw [u.cols _ (by omega) (by omega)];omega),
      pop0 (by intro z j t;rw [u.cols _ (by omega) (by omega)];omega)];omega
  · rw [u.strip _ (by omega)];omega
  · intro z b r t;rw [u.strip _ (by omega),u.strip _ (by omega)];omega
  · intro z p;by_cases b:3*a≤z
    · have :=(u.strip _ b).mp p;omega
    omega
  · intro z b r;rw [u.cols _ (by omega) (by omega)];omega
  · intro z b r;omega
  · rw [u.cols _ (by omega) (by omega)];omega
  · intro z b r;rw [u.strip _ (by omega)];omega
  intro z b;rw [u.strip _ (by omega)];omega

#print axioms spurLaw

end
end NearPass.Index
