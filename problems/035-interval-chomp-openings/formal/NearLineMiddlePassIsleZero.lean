import NearLineMiddlePassIsleNear
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1800000

open Anchor.Reserve
variable {u v w q d : Nat}


theorem Flex.lift (s : Size a c) (f : Flex a c i P) (b : 3*a-2≤x)
    (h : x<3*a+(c-2) ∨ i=a-4 ∧ x=4*a-5) : Flex a c i (cut a c P x) := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=f.hi
  refine ⟨⟨f.toFrame.keep (by omega),f.lo,f.hi,f.odd,
    fun _ l t=>survives (f.fullB _ l t) (by omega) (by omega),
    fun _ l t=>⟨fun p=>(f.fullC _ l t).mp p.1,
      fun d=>survives ((f.fullC _ l t).mpr d) (by omega) (by omega)⟩,
    fun _ l t y=>survives (f.fullD _ l t y) (by omega) (by omega)⟩,
    f.wide,fun p=>f.pin p.1,fun _ p=>f.roof _ p.1⟩

theorem badTransfer (n : ¬Bad a c P) (e : ∀ z,3*a<z → z<3*a+(c-2) → (Q z ↔ P z)) :
    ¬Bad a c Q := by
  rintro ⟨q,v,l,o,b,h,d,t,w⟩
  apply n
  refine ⟨q,v,l,o,b,h,d,?_,?_⟩
  · rw [popEq (Q:=Q) (by intro z j r;exact (e _ (by omega) r).symm)];exact t
  rcases w with w|⟨g,w⟩
  · left;exact fun _ j k=>(e _ (by omega) (by omega)).symm.trans (w _ j k)
  exact .inr ⟨g,fun _ j k=>(e _ (by omega) (by omega)).symm.trans (w _ j k)⟩

theorem keepIsland (s : Size a c) (d : Island a c P)
    (e : ∀ z,3*a≤z → z<3*a+(c-2) → (Q z ↔ P z)) : Island a c Q := by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  rcases d with d|⟨u,b,p,⟨m,g⟩,t⟩
  · exact .inl (fun q=>d ((e _ (by omega) (by omega)).mp q))
  refine .inr ⟨u,b,(e _ (by omega) (by omega)).mpr p,⟨m,g.byEq
    (fun _ j _=>e _ j (by omega))⟩,?_⟩
  rcases t with t|t
  · exact .inl ⟨t.1,fun _ l r p=>t.2 _ l r ((e _ (by omega) r).mp p)⟩
  have :=t.2.1
  exact .inr ⟨t.1,t.2.1,fun p=>t.2.2.1 ((e _ (by omega) (by omega)).mp p),
    (e _ (by omega) (by omega)).mpr t.2.2.2⟩

theorem isleDryLaw (s : Size a c) (dl : DryLaw a c) : IsleDryLaw a c := by
  intro P i f hi z y x ns odd island o
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have :=f.odd
  have fl : FlankLaw a c := flankLaw s
  by_cases j : P (3*a)
  case neg =>
    refine dl ⟨f.toCore,z,y,j,f.pin,by omega,f.roof⟩ f.wide x ?_ ns
    unfold weight at odd
    rw [Gap.add _ (j:=3*a+1) (by omega) (by omega),pop0 (l:=3*a) (r:=3*a+1)
      (by intro z l h;rw [show z=3*a by omega];exact j)] at odd
    omega
  have step : ∀ {t},t<c-2 → P (3*a+t) → pair a c P (a+(c-2)) (3*a+t) := by
    intro t j h
    apply f.stepD s (by omega) (by omega) (by omega) (fun _=>x) (by omega) j h
    refine .inl ⟨j,?_,.inl rfl⟩
    unfold LowParity;rw [show c-2-(c-1)=0 by omega,Nat.add_zero];exact odd
  apply recursion.mpr;refine ⟨id,?_⟩
  rintro ⟨b,w⟩
  by_cases r:b<2*a
  · exact f.noB s (fun _ l v e=>isleEarly s f.toCore x j island l v e)
      (fun _=>refute (step (by omega : 0<c-2) (by simpa using j)).1)
      (fun _ l h n=>fl f ns (by omega) (by omega) n) (lastAny s f.toCore f.roof
        (fun p=>False.elim (z p))) r w
  by_cases h:b<3*a
  · have d : b<3*a-3 := by
      have : b≠3*a-3 := fun h=>z (h ▸ w.1)
      have : b≠3*a-2 := fun h=>y (h ▸ w.1)
      have : b≠3*a-1 := fun h=>x (h ▸ w.1)
      omega
    obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt r)
    have :=(f.fullC _ (by omega) d).mp w.1
    by_cases k:t<c-2
    · exact f.nearIsle s hi z (iff_of_false y x) ns odd o k w
    obtain ⟨_,g⟩:=f.cReply s (by omega : c-2≤t) (by omega) (by omega)
    exact refute g.2 w
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt h)
  by_cases k:t<c-2
  · exact refute (step k w.1).2 w
  have : t≠c-2:=fun e=>f.pin (e ▸ w.1)
  have := f.noD s w.1 (by omega) (f.roof _ w.1)
  obtain ⟨_,m⟩:=f.dReply s (by omega : c-1≤t) (by omega) (by omega)
  exact refute m.2 w

#print axioms isleDryLaw

end
end NearPass.Index
