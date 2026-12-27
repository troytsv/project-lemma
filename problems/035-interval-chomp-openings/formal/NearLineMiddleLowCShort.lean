import NearLineMiddleLowCOneClose
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


theorem assemble (s : Size a c) (_h : x≤c-2) (l : 3≤y) (r : y≤x) (o : y%2=1)
    (e : x=y ∨ x%2=0) (g : pairs P (a+3) (a+y))
    (v : x≠y → ¬P (a+y)) (w : pairs P (a+y+1) (a+x)) :
    Paired a x P := by
  have := s.offset; have := s.width
  let f (i : Nat) := if (i<y ∧ i%2=1) ∨ (y<i ∧ i%2=0) then i+1 else i-1
  refine ⟨f,?_⟩
  rintro i ⟨m,n,p⟩
  have ne : i≠y := by
    intro k; exact v (by omega) (k ▸ p)
  have d : P (a+f i) := by
    unfold f
    split
    · by_cases u : i<y
      · exact (g (a+i) (by omega) (by omega) (by omega)).mp p
      exact (w (a+i) (by omega) (by omega) (by omega)).mp p
    rw [show a+(i-1)=a+i-1 by omega]
    by_cases u : i<y
    · exact (g _ (by omega) (by omega) (by omega)).mpr (by rwa [show a+i-1+1=a+i by omega])
    exact (w _ (by omega) (by omega) (by omega)).mpr (by rwa [show a+i-1+1=a+i by omega])
  refine ⟨⟨?_,?_,d⟩,?_,?_,?_⟩
  all_goals unfold f; repeat' first | split | omega

theorem oneY (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (ext : ExtendedELaw a c) (u : Twin a c 1 P)
    (n : above a P%2=0) (l : 5≤y) (r : y<c-2) (o : y%2=1)
    (lo : ∀ i, i<c-2 → (P (a+i) ↔ i≠2 ∧ i≠y))
    (hi : ∀ i, a+k a c≤i → i<2*a → P i) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even
  have t := hi _ (by unfold k; omega : a+k a c≤2*a-1) (by omega)
  have g : pairs P (a+3) (a+y) := by
    intro i b k' _
    rw [show i=a+(i-a) by omega,show a+(i-a)+1=a+(i-a+1) by omega,
      lo _ (by omega),lo _ (by omega)]
    omega
  have w : pairs P (a+y+1) (a+(c-2)) := by
    intro i b k' h
    rw [show i=a+(i-a) by omega,show a+(i-a)+1=a+(i-a+1) by omega,
      lo _ (by omega),lo _ (by omega)]
    omega
  refine oneLaw (x:=c-2) s ll hl hh ext ⟨u,n,fun q => ((lo _ (by omega)).mp q).1 rfl,t,
    .inl rfl,by omega,lastH s t,?_,?_,assemble s (by omega) (by omega) (by omega)
      o (.inr (by omega)) g (fun _ p => ((lo _ r).mp p).2 rfl) w⟩
  · unfold H; rw [popfull (by intro z b j; exact hi z (by omega) j)]; unfold k; omega
  have d : pop P a (a+3)+1=a+3-a := by
    apply cutCount (x:=a+2) (by omega) (by omega)
    intro z b j; rw [show z=a+(z-a) by omega,lo _ (by omega)]; omega
  have q : pop P (a+3) (a+(c-2))+1=a+(c-2)-(a+3) := by
    apply cutCount (x:=a+y) (by omega) (by omega)
    intro z b j; rw [show z=a+(z-a) by omega,lo _ (by omega)]; omega
  unfold U; rw [Gap.add _ (j:=a+3) (by omega) (by omega)]; omega

end
end NearPass.LowC
namespace NearPass
open Interval NearRim LowC
theorem shortLaw {a c : Nat} (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (ext : ExtendedELaw a c) : ShortLaw a c := by
  have := s.offset; have := s.width; have := s.even
  refine ⟨?_,fun t e b l h u v k n => twoLaw s ll hl hh ⟨t,e,b,l,h,u,v,k,n⟩,
    emptyTwo s ll hl hh, lastTwo s ll hl hh⟩
  intro P u n d q t g m v
  refine oneLaw (x:=c-3) s ll hl hh ext ⟨u,n,d,t,.inr rfl,fun _ => q,g,m,?_,
    assemble s (by omega) (by omega) (by omega) (by omega) (.inl rfl) v (by omega)
      (by intro i l r; omega)⟩
  have p : pop P a (a+3)+1=a+3-a := by
    apply cutCount (x:=a+2) (by omega) (by omega)
    intro z l r
    refine ⟨fun h e => d (e ▸ h),fun w => ?_⟩
    have : z=a ∨ z=a+1 := by omega
    rcases this with rfl|rfl
    · exact u.2.1
    exact u.2.2.1
  have := v.even (by omega)
  unfold U; rw [Gap.add _ (j:=a+3) (by omega) (by omega)]; omega

#print axioms shortLaw
end NearPass

