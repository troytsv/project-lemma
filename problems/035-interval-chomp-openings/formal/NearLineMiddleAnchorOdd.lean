import NearLineMiddleHallNear
import NearLineMiddleAnchorRemove
namespace NearPass.Anchor
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

structure OddEnd (a c m t : Nat) (P : Board) extends Frame a c P where
  odd : m%2=1
  top : m<c-2
  pos : 1<t
  hi : t≤c-2
  eb : above a P%2=1
  last : ¬P (2*a-1)
  zero : P a
  tail : P (a+m)
  origin : P (2*a)
  start : U a P t%2=0
  stop : H a c P t%2=1
  bp : pairs P (a+1) (a+m)
  cp : pairs P (2*a+1) (2*a+m)
  roof : ∀ z, P z → z<2*a+m
  mode : m<t ∨ (t=2 ∧ P (a+1) ∧ ¬P (2*a+1))

theorem noHigh (p : P a) : ¬HighTest a c P x := by
  intro u
  obtain ⟨b,_,v,o,_⟩ := u.minOdd
  exact v.2 0 (by omega) p

theorem oddZero (s : Size a c) (ll : LowLaw a c)
    (f : Frame a c P) (z : P a) (_l : 0<t) (v : t<c-1)
    (j : U a P t%2=0) (w : H a c P t%2=1)
    (h : ∃ b, b<t ∧ MinB a (cut a c P a) b ∧ b%2=1) :
    won a c (cut a c P a) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have n : U a (cut a c P a) t+1=U a P t := dPop (by omega) (by omega) (by omega) z
  have n' : H a c (cut a c P a) t=H a c P t := cPop (by omega) (by omega)
  intro u
  apply (recursion.mp u).2
  exact ⟨_,(ll _ (f.keep (by omega)) t v).mpr ⟨by omega,by omega,.inl ⟨pop0
    (by intro i d e p; have := p.2; unfold D at this; omega),h⟩⟩⟩

theorem shiftMin (s : Size a c) (_l : 0<m) (r : m<a) (q : m%2=1)
    (u : pairs P (a+1) (a+m)) (p : P (a+m)) :
    ∃ b, b≤m ∧ MinB a (cut a c P a) b ∧ b%2=1 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  obtain ⟨z,j,h,w,i⟩ := popMin (show pop P (a+1) (a+m+1)≠0 from
    fun e => popVoid e (by omega) (by omega) p)
  obtain ⟨b,rfl⟩ := Nat.exists_eq_add_of_le (show a≤z by omega)
  refine ⟨b,by omega,⟨survives w (by omega) (by omega),?_⟩,?_⟩
  · intro t e f
    have := f.2; unfold D at this
    exact i _ (by omega) (by omega) f.1
  by_cases o : b%2=1
  · exact o
  have v := u (a+(b-1)) (by omega) (by omega) (by omega)
  rw [show a+(b-1)+1=a+b by omega] at v
  exact False.elim (i _ (by omega) (by omega) (v.mpr w))

theorem OddEnd.zeroMove (s : Size a c) (ll : LowLaw a c)
    (h : OddEnd a c m t P) : won a c (cut a c P a) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := h.odd; have := h.top; have := h.hi; have := h.pos
  apply oddZero s ll h.toFrame h.zero (by omega) (by omega) h.start h.stop
  rcases h.mode with v|⟨_,p,_⟩
  · obtain ⟨i,b,n,w⟩ := shiftMin s (by omega) (by omega) h.odd h.bp h.tail
    exact ⟨i,by omega,n,w⟩
  exact ⟨1,by omega,⟨survives p (by omega) (by omega),
    fun j d q => q.2 (by unfold D; omega)⟩,rfl⟩

theorem OddEnd.cpair (s : Size a c) (h : OddEnd a c m t P)
    (l : 2*a+1≤i) (_u : i+1<2*a+m) (o : i%2=1) :
    OddEnd a c m t (duo a c P i (i+1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := h.odd; have := h.top; have := h.hi
  have same : ∀ z, z<2*a+1 → (duo a c P i (i+1) z ↔ P z) :=
    fun z b => duoSame (by omega) (by omega) (by omega) (by omega)
  have eq : ∀ l r, r≤2*a+1 → pop (duo a c P i (i+1)) l r=pop P l r :=
    fun _ _ e => popEq (fun z _ w => same _ (by omega))
  refine ⟨duoFrame h.toFrame (by omega) (by omega),h.odd,h.top,h.pos,h.hi,
    by unfold above; rw [eq _ _ (by omega)]; exact h.eb, fun w => h.last w.1.1,
    (same _ (by omega)).mpr h.zero,(same _ (by omega)).mpr h.tail,(same _ (by omega)).mpr h.origin,
    by unfold U; rw [eq _ _ (by omega)]; exact h.start,
    by unfold H; rw [eq _ _ (by omega)]; exact h.stop,
    h.bp.byEq (by omega) (fun z _ w => same _ (by omega)),
    h.cp.drop (i:=i) (by omega) (fun z _ w => duoBefore (by omega) (by omega)) (by omega),
    fun z p => h.roof z p.1.1,?_⟩
  exact h.mode.imp_right (fun ⟨k,v,g⟩ => ⟨k,(same _ (by omega)).mpr v,fun w=>g w.1.1⟩)

theorem OddEnd.bpair (s : Size a c) (h : OddEnd a c m t P)
    (l : 0<i) (u : i+1<m) (o : i%2=1) (p : P (a+i)) (q : P (a+i+1))
    (v : P (2*a+i)) : OddEnd a c m t (duo a c P (a+i) (a+i+1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := h.odd; have := h.top; have := h.hi
  have g : m<t ∨ (t=2 ∧ 1<i ∧ P (a+1) ∧ ¬P (2*a+1)) := by
    rcases h.mode with r|⟨b,d,w⟩
    · exact .inl r
    have : i≠1 := fun z => w (z ▸ v)
    exact .inr ⟨b,by omega,d,w⟩
  refine ⟨duoFrame h.toFrame (by omega) (by omega),h.odd,h.top,h.pos,h.hi,?_,
    fun w => h.last w.1.1,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr h.zero,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr h.tail,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr h.origin,?_,?_,
    h.bp.drop (i:=a+i) (by omega) (fun z _ w => duoBefore (by omega) (by omega)) (by omega),
    h.cp.restrict (i:=2*a+i) (by omega) ?_ (by omega),
    fun z p => h.roof z p.1.1,?_⟩
  · have n := duoCount (a:=a) (l:=a) (r:=2*a) p q (by omega) (by omega)
      (by omega) (by omega) (by omega) (by omega) c
    have := h.eb; unfold above at *; omega
  · have := h.start; unfold U at *
    rcases g with g|⟨_,_,_⟩
    · have n := duoCount (a:=a) (l:=a) (r:=a+t) p q (by omega) (by omega)
        (by omega) (by omega) (by omega) (by omega) c
      omega
    rw [popEq (Q:=P) (fun z l w => duoSame (by omega) (by omega) (by omega) (by omega))]
    assumption
  · unfold H
    rw [popEq (Q:=P) (fun z l w => duoSame (by omega) (by omega) (by omega) (by omega))]
    exact h.stop
  · intro z b d; rw [duoEq]; apply and_congr_right; intro _; unfold D; omega
  exact g.imp_right (fun ⟨k,_,v,g⟩ =>
    ⟨k,(duoSame (by omega) (by omega) (by omega) (by omega)).mpr v,fun w=>g w.1.1⟩)

theorem splitShift (h : pairs P (l+1) (l+m)) (q : P l) (o : m%2=1)
    (v : l<x) (u : x≤l+m) (e : pop P l x%2=0) : x<l+m ∧ x%2=l%2 ∧ P (x-1) := by
  have one := popfull (l:=l) (r:=l+1) (P:=P)
    (by intro i a b; rwa [show i=l by omega])
  rw [Gap.add _ (j:=l+1) (by omega) (by omega)] at e
  by_cases b : x%2=(l+1)%2
  · have := (h.sub (j:=x) (Nat.le_refl _) u rfl).even b; omega
  have := (h.sub (j:=x-1) (Nat.le_refl _) (by omega) rfl).even (by omega)
  refine ⟨by omega,by omega,?_⟩
  apply Classical.byContradiction; intro k
  have d : pop P (l+1) (x-1+1)=pop P (l+1) x := by rw [Nat.sub_add_cancel (by omega)]
  rw [pop,ite_eq_left (show l+1≤x-1 by omega),bit0 k] at d
  omega

theorem oddEnd (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (f : OddEnd a c m t P) : Loss a c off P := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  apply solve (OddEnd a c m t) _ f
  intro Q h
  have := h.top; have := h.odd; have o := h.eb
  refine ⟨fun z p => by have := h.roof z p; omega,?_,?_⟩
  · apply Hall.classify s ll hl h.toFrame _ (fun _ _ => noHigh h.zero)
    rintro x _ ⟨_,_,⟨_,b,_,v,o⟩|⟨_,_,_,d⟩⟩
    · exact v.2 0 (by omega) h.zero
    exact h.last d
  intro z l p
  have := h.roof z p
  by_cases c0 : z=2*a
  · subst z
    have e : above a (cut a c Q (2*a))=above a Q := cPop (by omega) (by omega)
    exact .inl (Hall.nearOdd s ll hl (h.toFrame.keep (by omega)) (by omega)
      (fun r => r.2 (.inl rfl)) (fun z p => by have := h.roof z p.1; omega))
  by_cases c1 : 2*a<z
  · obtain ⟨i,g,t,n,p,q,r⟩ := h.cp.mate p c1 (by omega) (by omega)
    exact again p q (by omega) (by omega) (by omega) r (h.cpair s g t (by omega))
  by_cases b0 : z=a
  · subst z; exact .inl (h.zeroMove s ll)
  have n : above a (cut a c Q z)+1=above a Q := dPop (by omega) l (by omega) p
  have q := survives (a:=a) (c:=c) h.origin (show 2*a≠z by omega) (by omega)
  by_cases e : T a (cut a c Q z) a%2=1
  · have d : T a (duo a c Q z (2*a)) a+1=T a (cut a c Q z) a :=
      dPop (by omega) (by omega) (by omega) q
    have b : above a (duo a c Q z (2*a))=above a (cut a c Q z) :=
      cPop (by omega) (by omega)
    apply Or.inl; apply Hall.done q
    change Loss a c off (duo a c Q z (2*a))
    exact hh.near (duoFrame h.toFrame l (by omega))
      (fun z p => by have := h.roof z p.1.1; omega)
      ((duoSame (by omega) (by omega) (by omega) (by omega)).mpr h.zero)
      (fun d => d.2 (.inl rfl)) (by omega) (by omega)
  have eq : T a (cut a c Q z) a=pop Q (2*a) (min (z+a) (2*a+m)) := by
    unfold T
    rw [Gap.add _ (j:=min (z+a) (2*a+m)) (by omega) (by omega),
      pop0 (l:=min (z+a) (2*a+m)) (by intro i l' _ d; have := h.roof i d.1; have := d.2; unfold D at this; omega), Nat.add_zero]
    apply popEq; intro i d k
    exact ⟨fun w => w.1, fun w => survives w (by omega) (by omega)⟩
  obtain ⟨v,w,d⟩ := splitShift (x:=min (z+a) (2*a+m)) h.cp h.origin h.odd
    (by omega) (by omega) (by omega)
  obtain ⟨i,hi⟩ := Nat.exists_eq_add_of_le (show a≤z-1 by omega)
  -- Write the two consecutive B positions using the smaller index.
  have j : z=a+i+1 := by omega
  have k : Q (2*a+i) := by rwa [show 2*a+i=min (z+a) (2*a+m)-1 by omega]
  have b := Hall.forced (i:=i) s h.toFrame k (by omega) (by omega) (by omega) (by omega)
  rw [j] at p ⊢
  exact again b p (by omega) (by omega) (by omega) (.inr rfl)
    (h.bpair s (by omega) (by omega) (by omega) b p k)

#print axioms oddEnd

end
end NearPass.Anchor
