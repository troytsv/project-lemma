import NearLineMiddleLowCTwin
import NearLineMiddleAnchorShift
namespace NearPass.Anchor
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

structure Pen (a c : Nat) (P : Board) : Prop where
  twin : Twin a c 2 P
  even : above a P%2=0
  low : P (a+2)
  edge : P (a+(c-3))
  final : P (2*a-1)
  start : U a P (c-3)%2=0
  stop : H a c P (c-3)=1
  large : 1≤H a c P 2
  one : P (a+k a c+1)
  odd : H a c P 2%2=1

theorem Pen.mid (s : Size a c) (h : Pen a c P) :
    pop P (a+k a c+2) (2*a-1)+1=H a c P 2 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  unfold H
  rw [Gap.add _ (r:=2*a) (j:=2*a-1) (by omega) (by omega),
    popfull (l:=2*a-1) (fun z l u => by rw [show z=2*a-1 by omega]; exact h.final)]
  omega

theorem Pen.notPen (s : Size a c) (h : Pen a c P) : ¬P (2*a-2) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have n := h.stop
  unfold H at n
  intro p
  rw [show a+k a c+(c-3)=2*a-2 by omega,firstBit p (by omega)] at n
  · have t : pop P (2*a-2+1) (2*a)≠0 := fun d => popVoid d (by omega) (by omega) h.final
    omega

theorem Pen.split (s : Size a c) (ll : LowLaw a c) (h : Pen a c P)
    (j : a<z) (u : z≤a+2) (p : P z) : won a c (cut a c P z) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have n : U a (cut a c P z) (c-3)+1=U a P (c-3) := dPop (by omega) (by omega) (by omega) p
  have := h.start
  apply oneTest (t:=c-3) s ll (h.twin.1.keep (by omega)) (survives h.twin.2.2.2.1
    (by omega) (by omega)) (survives h.final (by omega) (by omega)) (by omega) (by omega)
  · have e : T a (cut a c P z) (c-3)=1 := popSingle (by omega) (by omega)
      (survives h.twin.2.2.2.1 (by omega) (by omega)) (by
        intro i l r q; have := h.twin.2.2.2.2.2 i q.1 l; have := q.2; unfold D at this; omega)
    rw [e]
  unfold H; rw [cPop (by omega) (by omega)]; exact h.stop

theorem Pen.load (s : Size a c) (h : Pen a c P) (l : a+2<z) (u : z<2*a-1)
    (j : a+k a c+2≤y) (v : y<2*a-1) (p : P z) (q : P y) (e : y≠z) :
    Twin a c 2 (duo a c P z y) ∧ above a (duo a c P z y)%2=0 ∧
    P (a+2) ∧ duo a c P z y (a+2) ∧ duo a c P z y (2*a-1) ∧
    H a c (duo a c P z y) (c-3)=1 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have zn : z≠2*a-2 := fun w => h.notPen s (w ▸ p)
  have yn : y≠2*a-2 := fun w => h.notPen s (w ▸ q)
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show a≤z by omega)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show a≤y by omega)
  have t := LowC.twinPair s (by omega) h.twin h.even (by omega) (by omega) (by omega)
    (by omega) (by omega) p q
  refine ⟨t.1,t.2,h.low,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr h.low,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr h.final,?_⟩
  unfold H
  rw [popEq (Q:=P) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))]
  exact h.stop

theorem pen (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (sl : ShortLaw a c) (f : Pen a c P) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  apply solve (Pen a c) _ f
  intro Q h
  have b := LowC.twinBound s (by omega) h.twin; have o := h.odd; have g := h.large
  refine ⟨fun z p => by have := b z p; omega,?_,?_⟩
  · apply Hall.classify s ll hl h.twin.1 _ (fun _ _ => noHigh h.twin.2.1)
    rintro i v ⟨odd,_,⟨_,_,_,m,w⟩|⟨_,n,d,_⟩⟩
    · exact m.2 0 (by omega) h.twin.2.1
    by_cases e : 2<i
    · rw [LowC.twinC s (by omega) (by omega) h.twin e] at n; omega
    by_cases b : i=2
    · subst i; unfold U at odd
      rw [firstBit h.twin.2.1 (by omega),firstBit h.twin.2.2.1 (by omega),
        pop0 (by intros;omega)] at odd; omega
    unfold H at d g
    rw [Gap.add _ (j:=a+k a c+1) (by omega) (by omega),firstBit h.one (by omega)] at d
    rw [show a+k a c+1+1=a+k a c+2 by omega] at d; omega
  intro z l p
  by_cases v : 2*a≤z
  · exact .inl (LowC.twinHigh s hh (by omega) (by omega) h.twin h.even v p)
  by_cases i : z=a
  · subst z; exact .inl (LowC.pure0 s hh h.twin.1 b h.even p)
  by_cases j : z≤a+2
  · exact .inl (h.split s ll (by omega) j p)
  by_cases k' : z=2*a-1
  · subst z
    have n : above a (cut a c Q (2*a-1))+1=above a Q := dPop (by omega) l (by omega) p
    have := h.even
    have t := LowC.twinDrop s (by omega) h.twin (x:=a-1) (by omega) (by omega)
    rw [show a+(a-1)=2*a-1 by omega] at t
    exact .inl (sl.last t (by omega) (fun q => q.2 (.inl rfl)))
  have := h.mid s
  have start := h.start
  by_cases d : a+k a c+2≤z
  · obtain ⟨y,r,w,q,e⟩ := popOther d (show z<2*a-1 by omega) p (by omega)
    obtain ⟨t,n,_,p2,last,stop⟩ := h.load s (by omega) (by omega) r w p q e
    refine .inr ⟨y,survives q e (by omega),t,n,p2,?_,last,?_,stop,?_,?_,?_⟩
    · exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr h.edge
    · change U a (duo a c Q z y) (c-3)%2=0
      unfold U; rw [popEq (Q:=Q) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))]
      exact start
    · have eq : H a c (cut a c (cut a c Q z) y) 2≠0 := fun n =>
        popVoid n (by omega) (by omega) last
      omega
    · exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr h.one
    all_goals
      have eq : H a c (cut a c (cut a c Q z) y) 2+2=H a c Q 2 :=
        duoCount p q e.symm d (by omega) r (by omega) (by omega) c
      omega
  by_cases empty : H a c Q 2=1
  · have q := h.final
    have e : above a (duo a c Q z (2*a-1))+2=above a Q :=
      duoCount p q (by omega) l (by omega) (by omega) (by omega) (by omega) c
    have := h.even
    have t : Twin a c 2 (duo a c Q z (2*a-1)) := by
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le l
      rw [show 2*a-1=a+(a-1) by omega]
      exact LowC.twinDrop s (by omega) (LowC.twinDrop s (by omega) h.twin
        (by omega) (by omega)) (by omega) (by omega)
    apply Or.inl; apply Hall.done (survives q (by omega) (by omega))
    apply sl.empty t (by omega) ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr h.low)
    · have n : H a c (duo a c Q z (2*a-1)) 2+1=H a c Q 2 := popDrop
        (by omega) (by omega) q (by intro i l v; rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
      omega
    by_cases b : z=a+(c-3)
    · have h0 : pop Q (a+3) (a+(c-3))≠0 := by
        unfold U at start
        rw [firstBit h.twin.2.1 (by omega),firstBit h.twin.2.2.1 (by omega),
          firstBit (i:=a+2) h.low (by omega)] at start
        rw [show a+2+1=a+3 by omega] at start; omega
      obtain ⟨y,l,v,p⟩ := popPoint h0
      obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (show a≤y by omega)
      exact ⟨i,by omega,by omega,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr p⟩
    exact ⟨c-3,by omega,by omega,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr h.edge⟩
  obtain ⟨y,r,w,q⟩ := popPoint (show pop Q (a+k a c+2) (2*a-1)≠0 by omega)
  obtain ⟨t,n,_,p2,last,stop⟩ := h.load s (by omega) (by omega) r w p q (by omega)
  have e : H a c (duo a c Q z y) 2+1=H a c Q 2 := popDrop r (by omega) q (by
    intro i l v; rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
  apply Or.inl; apply Hall.done (survives q (by omega) (by omega))
  by_cases low : z<a+(c-3)
  · apply sl.two t n p2 last (by omega) (x:=c-2) (by omega) (by omega)
    · exact popSingle (by omega) (by omega) last (by intros; omega)
    have b : U a (duo a c Q z y) (c-2)+1=U a Q (c-2) := popDrop (by omega) (by omega) p (by
      intro i l v; rw [duoBefore (by omega) (by omega)]; exact and_congr_right (fun _ => by omega))
    have h' : U a Q (c-2)=U a Q (c-3)+1 := by
      unfold U; rw [Gap.add _ (j:=a+(c-3)) (by omega) (by omega),
        popfull (l:=a+(c-3)) (by intro i j v; rw [show i=a+(c-3) by omega]; exact h.edge)]
      omega
    omega
  apply sl.two t n p2 last (by omega) (by omega) (by omega) stop
  unfold U; rw [popEq (Q:=Q) (fun z l r => duoSame (by omega) (by omega) (by omega) (by omega))]
  exact start

end
end NearPass.Anchor
