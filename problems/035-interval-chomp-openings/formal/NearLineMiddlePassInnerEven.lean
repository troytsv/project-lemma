import NearLineMiddlePassInnerKeep
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500



theorem evenCLaw (s : Size a c) (sw : Hinge.GuardedLaw a c)
    (nl : NotchLaw a c) (bl : BarsLaw a c) : EvenCLaw a c := by
  intro P l f
  refine Anchor.solve (EvenC a c l) ?_ f
  intro P u
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  refine ⟨fun _ h=>by have :=u.limit _ h;omega,u.free s,?_⟩
  intro z j p
  by_cases h:z<2*a
  · obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le j
    exact .inl (u.allB s sw nl bl (.inl u) (by omega))
  by_cases t:z<3*a
  · by_cases v:won a c (cut a c P z)
    · exact .inl v
    obtain ⟨n,b,g⟩:=u.noHighC s p (by omega) t v
    have q:=u.onC s p g (by omega) (by omega) (by omega) (by omega) (by omega)
    apply again p g (by omega) (by omega) (by omega) (.inl rfl)
    refine ⟨q,fun h=>u.first h.1.1,?_⟩
    rw [pop0 (by intro w j r h;have :=h.2;unfold D at this;omega)]
  have m:=u.limit _ p
  by_cases g:z<3*a+(l-1)
  · have nz : z≠3*a := fun e=>u.empty (e ▸ p)
    have no : z≠3*a+1 := fun e=>u.first (e ▸ p)
    obtain ⟨i,b,r,o,w,v,d⟩:=u.strip.mate p (by omega) g (by omega)
    apply again w v (by omega) (by omega) (by omega) d
    refine ⟨u.keepTwo s w v (by omega) (.inr ⟨by omega,by omega⟩) (u.strip.drop (by omega)
        (fun _ _ _=>duoBefore (by omega) (by omega)) o),fun p=>u.first p.1.1,?_⟩
    rw [popEq (Q:=P) (by intro z j r;exact duoSame (by omega) (by omega) (by omega) (by omega))]
    exact u.even
  obtain ⟨y,b,r,w,e⟩:=popOther (by omega) (by omega) p u.even
  apply again p w e.symm (by omega) (by omega) (.inl rfl)
  refine ⟨u.onD s p w e.symm (by omega) (by omega) (by omega) (by omega),fun h=>u.first h.1.1,?_⟩
  have :=duoCount (a:=a) p w e.symm (by omega : 3*a+k a c+l≤z) (by omega : z<4*a-4)
    b r (by omega) c
  have :=u.even;omega

theorem OddC.high (s : Size a c) (u : OddC a c l h P) (ev : EvenCLaw a c) (p : P x)
    (b : 3*a+k a c+l≤x) : pair a c P x (3*a+1) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl;have :=u.lo;have :=u.hi;have :=u.odd
  have :=u.near;have :=u.top;have :=u.even
  have :=(u.upper _ b).mp p
  have q:=u.lower (3*a+1) (by omega) (by omega)
  apply both p q (by omega) (by omega) (by omega)
  apply ev (l:=l)
  refine ⟨u.onD s p q (by omega) (by omega) (by omega) (by omega) (by omega),
    fun h=>h.2 (.inl rfl),?_⟩
  have cnt : pop (duo a c P x (3*a+1)) (3*a+k a c+l) (4*a-4)+1=
      pop P (3*a+k a c+l) (4*a-4) := by
    refine popDrop b (by omega) p ?_
    intro z j t;rw [duoBefore (by omega) (by omega)]
    exact and_congr_right (fun _=>by omega)
  rw [Gap.add P (l:=3*a+k a c+l) (r:=4*a-4) (j:=3*a+k a c+h) (by omega) (by omega),
    popfull (r:=3*a+k a c+h) (by intro z j t;exact (u.upper _ j).mpr t),
    pop0 (P:=P) (l:=3*a+k a c+h) (by intro z j t;rw [u.upper _ (by omega)];omega)] at cnt
  omega


end
end NearPass.Index
