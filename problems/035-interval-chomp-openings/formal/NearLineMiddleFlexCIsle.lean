import NearLineMiddleFlexCIsleMove
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n w : Nat} {P Q R : Board}
set_option maxHeartbeats 1900000
namespace Isle
open Anchor.Reserve Switch Tall
variable {u v q d : Nat}

theorem noLast (s : Size a c) (f : Flex a c i P) (tr : weight a c P%2=0) :
    Quiet a c P (3*a-1) := by
  have := s.width;have := s.offset;have := s.even
  let Q := duo a c P (3*a-1) (a+(c-2))
  have bound : ∀ z, Q z → z<2*a+(c-2) ∨ 3*a+(c-2-(c-1))≤z ∧ z<3*a+(c-2) := by
    intro z h
    have := h.1.2;have := h.2;unfold D at *;omega
  have row : ∀ z, 2*a≤z → z<2*a+(c-2) → Q z := by
    intro z l h;exact ⟨⟨f.before s l (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  apply refute (y:=a+(c-2))
  refine ⟨survives (f.fullB _ (by omega) (by omega)) (by omega) (by omega),?_⟩
  refine (common s).mid (P:=Q) (j:=c-2) (duoFrame f.toFrame (by omega) (by omega)) (by omega)
    (by unfold k;omega) ?_ (fun _ j=>row _ (by omega) (by omega)) bound ?_ ?_ ?_
  · intro z j;unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (f.fullB _ (by omega) (by omega))];omega
  · unfold T
    rw [Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega),popfull row,
      pop0 (by intro z l h p;have := bound _ p;omega)]
    omega
  · rw [popEq (Q:=P) (fun z j w=>by unfold Q;rw [duoEq,and_iff_left (by unfold D;omega)])]
    exact tr
  rw [pop0 (by intros;omega)]


theorem combine (s : Size a c) (fl : FlankLaw a c) (f : Flex a c i P) (short : i<a-4)
    (z : ¬P (3*a-3)) (n : ¬Bad a c P)
    (small : ∀ t,2≤t → t<c-2 → t%2=0 → Quiet a c P (a+t))
    (mid : ¬P (3*a-1) → Quiet a c P (a+(c-2)))
    (near : ∀ t,t<c-2 → Quiet a c P (2*a+t))
    (y : Quiet a c P (3*a-2)) (x : Quiet a c P (3*a-1))

    (low : ∀ t,t<c-2 → P (3*a+t) → Quiet a c P (3*a+t)) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have :=f.wide
  refine recursion.mpr ⟨id,?_⟩
  rintro ⟨b,w⟩
  by_cases j : b<2*a
  · exact f.noB s small mid (fun _ l h d=>fl f n (by omega) (by omega) d)
      (lastAny s f.toCore f.roof (by omega)) j w
  by_cases r : b<3*a
  · by_cases e : b=3*a-2
    · exact y (e ▸ w)
    by_cases e' : b=3*a-1
    · exact x (e' ▸ w)
    have : b≠3*a-3 := fun h=>z (h ▸ w.1)
    obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt j)
    by_cases h : d<c-2
    · exact near _ h w
    have := (f.fullC _ (by omega) (by omega)).mp w.1
    obtain ⟨_,g⟩:=f.cReply s (by omega : c-2≤d) (by omega) (by omega)
    exact refute g.2 w
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt r)
  by_cases h : d<c-2
  · exact low _ h w.1 w
  have j : d≠c-2 := fun z=>f.pin (z ▸ w.1)
  have := f.noD s w.1 (by omega) (f.roof _ w.1)
  obtain ⟨_,m⟩:=f.dReply s (by omega : c-1≤d) (by omega) (by omega)
  exact refute m.2 w


end Isle

theorem isleFull (s : Size a c) (fl : FlankLaw a c) (dl : IsleDryLaw a c) (rl : RunLaw a c) :
    IsleFull a c := by
  intro i P f short tr d rd n
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  induction e : weight a c P using Nat.strongRecOn generalizing P with
  | ind v ih =>
    have step : ∀ Q, weight a c Q<weight a c P → Isle.Valid a c i Q → Loss a c off Q := by
      rintro Q h ⟨f,g,k,q,m⟩
      exact ih _ (by omega) f g k q m rfl
    exact Isle.combine s fl f.1 short f.2.1 n
      (fun _ l h d=>dawnLaw s rl f short tr l h d)
      (fun q=>False.elim (q f.2.2.2.1))
      (fun _ l=>Isle.near s f short rd l)
      (fun p=>f.2.2.1 p.1) (Isle.noLast s f.1 d)
      (fun _ l p=>Isle.moving s dl ⟨f,tr,d,rd,n⟩ short step l p)

#print axioms isleFull
end
end NearPass.Index
