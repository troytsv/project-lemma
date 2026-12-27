import NearLineMiddleFlexCTallRun
import NearLineMiddleAnchorReserveLow
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n w : Nat} {P Q R : Board}
set_option maxHeartbeats 1900000
namespace Tall
open Anchor.Reserve Switch
variable {u v q d : Nat}
theorem edgePanel (s : Size a c) (f : Flex a c (a-4) P)
    (blank : ¬P (3*a-3)) (y : ¬P (3*a-1)) (w : ¬P (3*a-2))
    (l : 1≤h) (ht : t=c-4) (v : t<c-2) (e : t%2=0) (g : Cut a t h x) :
    Panel a c h (duo a c P (a+t) x) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := s.offset;have := s.width
  unfold Cut at g
  let Q := duo a c P (a+t) x
  have b : ∀ j,j<c-2 → (Q (a+j) ↔ j≠h ∧ j≠t) := by
    intro j d;unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (f.fullB _ (by omega) (by omega))];omega
  have m : ∀ j,j≤h → U a Q j=j := by
    intro j d;unfold U
    rw [popfull (fun z l u=>by obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le l;exact (b i (by omega)).mpr (by omega))]
    omega
  refine ⟨duoFrame f.toFrame (by omega) (by omega),l,by omega,
    .inl (fun _ _ _=>(duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.fullB _ (by omega) (by omega))),
    fun _ _=>(b _ (by omega)).mpr (by omega),fun _ p=>((b _ (by omega)).mp p).1 rfl,?_,?_,?_⟩
  · intro j u r
    change U a Q j%2=h%2
    have dis : j=h ∨ j=t ∨ j=c-3 :=
      r.elim (fun _=>by omega) (fun n=>by apply Classical.byContradiction;intro _;exact n ((b j (by omega)).mpr (by omega)))
    by_cases d : j=h
    · subst j;rw [m _ (by omega)]
    have edge : U a Q (h+1)=h := by
      rw [stepN (show ¬Q (a+h) from fun p=>((b _ (by omega)).mp p).1 rfl),m _ (by omega)]
    have aux : ∀ i,h<i → i≤t → U a Q i=i-1 := by
      intro i x y;unfold U at *
      rw [Gap.add _ (j:=a+(h+1)) (by omega) (by omega),
        popfull (l:=a+(h+1)) (by
          intro z l u;obtain ⟨j,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
          exact (b _ (by omega)).mpr (by omega))]
      omega
    by_cases d : j=t
    · subst j;rw [aux _ (by omega) (by omega)];omega
    have k' : U a Q (t+1)%2=h%2 := by
      rw [stepN (show ¬Q (a+t) from fun p=>((b _ (by omega)).mp p).2 rfl)]
      by_cases w : h=t
      · rw [m _ (by omega),w]
      rw [aux _ (by omega) (by omega)];omega
    unfold U at *
    rw [Gap.add _ (j:=a+(t+1)) (by omega) (by omega),
      popfull (l:=a+(t+1)) (by
        intro z l u;obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show a≤z by omega)
        exact (b _ (by omega)).mpr (by omega))]
    omega
  · intro z d u;rw [duoEq];unfold D
    constructor
    · rintro ⟨p,b⟩
      have : z≠3*a-3 := fun e=>blank (e ▸ p)
      have : z≠3*a-1 := fun e=>y (e ▸ p)
      have : z≠3*a-2 := fun e=>w (e ▸ p)
      omega
    exact fun m=>⟨f.before s d (by omega),by omega⟩
  intro z p;have := p.1.2;have w:=p.2;unfold D at this w;omega
theorem edgePlay (s : Size a c) (f : Flex a c (a-4) P)
    (blank : ¬P (3*a-3)) (y : ¬P (3*a-1)) (w : ¬P (3*a-2))
    (l : 1≤h) (ht : t=c-4) (v : t<c-2) (e : t%2=0) (g : Cut a t h x)
    (p : P x) (run : Run P (3*a) (3*a+u))
    (tail : (h+1=t ∧ u=h) ∨
      (h+1≠t ∧ u+2≤h ∧ h≤u+3 ∧ P (3*a+u) ∧ (h=u+3 → h=t) ∧ (h≠t ∨ h=u+3 → ¬P (3*a+(u+1))))) :
    ¬ goodAt a c off P (a+t) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have panel:=edgePanel s f blank y w l ht v e g
  have := s.offset;have := s.width
  unfold Cut at g
  have sep : u=h ∨ (u+2≤h ∧ h≤u+3 ∧ (h=u+3 → h=t)) := by
    rcases tail with g|⟨_,_,_,_,z,_⟩<;>omega
  refine refute (y:=x) ⟨⟨p,by unfold D;omega⟩,fall s (P:=duo a c P (a+t) x) (r:=h) (u:=u) ⟨panel,?_,?_,?_,?_⟩⟩
  · rcases tail with o|⟨_,u,b,p,_,_⟩
    · exact .inl o.2
    exact .inr ⟨u,b,⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩⟩
  · intro z d r
    have :=panel.roof _ r
    have m := r.2;unfold D at m
    by_cases b : z=3*a+(u+1)
    · rcases tail with w|⟨_,_,_,_,_,k⟩
      · omega
      exact k (by omega) (b ▸ r.1.1)
    omega
  · obtain ⟨m,d⟩:=run
    exact ⟨_,d.byEq (fun _ _ _=>by rw [duoEq];exact and_iff_left (by unfold D;omega))⟩
  rintro w ⟨d,q,n⟩
  have m:=q.1.2;have k:=q.2;unfold D at m k
  have b : ∀ j,h≤j → j≤c-3 → j≠h → j≠t → w≤j := by
    intro j l y _ _
    apply Classical.byContradiction;intro z
    exact n j l (by omega)
      ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr (f.fullB _ (by omega) (by omega)))
  by_cases r : h+1=t
  · have :=b (h+2) (by omega) (by omega) (by omega) (by omega);omega
  have :=b (h+1) (by omega) (by omega) (by omega) (by omega);omega


theorem late (s : Size a c) (f : Flex a c (a-4) P)
    (blank : ¬P (3*a-3)) (y : ¬P (3*a-1)) (miss : ¬P (3*a-2))
    (ht : t=c-4) (res : ∃ u,u<c-2 ∧ P (3*a+u) ∧ Run P (3*a) (3*a+u) ∧ Tail a c P u)
    (l : 0<t) (v : t<c-2) (e : t%2=0) : ¬ goodAt a c off P (a+t) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  obtain ⟨u,b,p,⟨d,run⟩,j⟩:=res
  by_cases h : t-1≤u
  · rcases run.trim (i:=3*a+(t-1)) (by omega) (by omega) with g|⟨m,_,_,_,_,g,i,w⟩
    · exact edgePlay s f blank y miss (h:=t-1) (u:=t-1) (by omega) ht v e (.inr ⟨by omega,by omega,rfl⟩)
        (f.fullB _ (by omega) (by omega)) ⟨_,g⟩ (.inl ⟨by omega,rfl⟩)
    rw [show 3*a+(t-1)-1=3*a+(t-2) by omega] at g i
    exact edgePlay s f blank y miss (h:=t) (u:=t-2) (by omega) ht v e (.inl ⟨rfl,rfl⟩) w
      ⟨_,g⟩ (.inr ⟨by omega,by omega,by omega,i,by omega,by intros;omega⟩)
  rcases j with k|⟨o,t',n,q⟩
  · omega
  by_cases m : t=u+3
  · apply edgePlay s f blank y miss (h:=t) (u:=u) (by omega) ht v e (.inl ⟨rfl,rfl⟩) _
      ⟨_,run⟩ (.inr ⟨by omega,by omega,by omega,p,by omega,fun _=>n⟩)
    rwa [show t-1=u+2 by omega]
  exact edgePlay s f blank y miss (h:=u+2) (u:=u) (by omega) ht v e (.inr ⟨by omega,by omega,rfl⟩)
    (f.fullB _ (by omega) (by omega)) ⟨_,run⟩ (.inr ⟨by omega,by omega,by omega,p,by omega,fun _=>n⟩)
#print axioms late
end Tall
end
end NearPass.Index
