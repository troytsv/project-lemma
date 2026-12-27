import NearLineMiddleAnchorCore
namespace NearPass.Anchor
open Interval NearRim Band
noncomputable section
variable {a c x y i j l r z p h b t u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

theorem Core.endMove (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (hh : HallLaw a c) (h : Core a c x r t P) : won a c (cut a c P (2*a-1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := h.pos; have := h.top; have := h.le; have eb := h.evenB; have := h.evenX
  by_cases ex : ∃ i, x<i ∧ i≤c-2 ∧ U a (cut a c P (2*a-1)) i%2=0 ∧
      H a c (cut a c P (2*a-1)) i%2=1
  · obtain ⟨i,l,v,u,e⟩ := ex
    have p := (h.row (2*a+(r-1)) (by omega)).mpr (by omega)
    exact Hall.done (survives p (by omega) (by omega))
      (oddEnd s ll hl hh (h.odd s l v u e))
  let Q := cut a c P (2*a-1)
  have total : above a Q+1=above a P := dPop (by omega) (by omega) (by omega) h.last
  have n : U a Q (x+1)=U a P (x+1) := cPop (by omega) (by omega)
  have := h.toPlain.atNext
  have cold : H a c Q (x+1)%2=0 := by
    by_cases o : H a c Q (x+1)%2=1
    · exact False.elim (ex ⟨_,by omega,by omega,by change U a Q (x+1)%2=0; omega,o⟩)
    omega
  have nz : pop Q (a+(x+1)) (a+k a c+(x+1))≠0 := by
    unfold above at total eb; unfold H at cold; unfold U at n this
    rw [Gap.add _ (j:=a+(x+1)) (by omega) (by omega),
      Gap.add _ (l:=a+(x+1)) (j:=a+k a c+(x+1)) (by omega) (by omega)] at total
    omega
  obtain ⟨y,l,v,p,m⟩ := popMin nz
  apply Hall.done p
  have ne : y≠2*a-1 := fun b => p.2 (.inl b.symm)
  apply separated s ll hl hh (x:=x) (r:=min r (y-a))
  have g := h.toPlain.remove s p.1 h.last (by omega) (by omega) (by omega) (.inr (by omega))
  rw [swapped] at g
  refine ⟨g,fun d => d.1.2 (.inl rfl),⟨x+1,by omega,by omega,?_⟩,?_⟩
  · change H a c (cut a c Q y) (x+1)%2=0
    unfold H; rw [cPop (by omega) (by omega)]; exact cold
  intro z b d o
  change U a (cut a c Q y) z%2=1 at o
  change H a c (cut a c Q y) z%2=0
  unfold H; rw [cPop (by omega) (by omega)]
  by_cases j : y<a+z
  · have eq : U a (cut a c Q y) z+1=U a Q z := dPop (by omega) (by omega) j p
    by_cases u : H a c Q z%2=1
    · exact False.elim (ex ⟨z,b,d,by change U a Q z%2=0; omega,u⟩)
    unfold H at u; omega
  unfold U at o n this
  rw [Gap.add _ (j:=a+(x+1)) (by omega) (by omega),cPop (by omega) (by omega),
    pop0 (l:=a+(x+1)) (by intro i k r pi; exact m i k (by omega) pi.1)] at o
  omega

theorem Core.bound (s : Size a c) (h : Core a c x r t P) :
    pop P (a+k a c+t) (2*a-1)=0 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := h.high; have d := h.final
  unfold H at d
  rw [show 2*a=2*a-1+1 by omega,pop,ite_eq_left (show a+k a c+t≤2*a-1 by omega),
    bit1 h.last] at d
  omega

theorem Core.noGuard (s : Size a c) (h : Core a c x r t P)
    (p : P i) (l : a+t≤i) (u : i<2*a-1)
    (d : ∀ y, a+k a c+x≤y → y<2*a-1 → P y → y=i) :
    Separate a c x (min r (i-a)) (duo a c P i (2*a-1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := h.top; have := h.strict
  have eq : ∀ z, x≤z → H a c (duo a c P i (2*a-1)) z=0 := by
    intro z b
    apply pop0
    intro y k j p
    have := (duoBefore (by omega) (by omega)).mp p
    exact this.2.1 (d y (by omega) (by omega) this.1)
  exact ⟨h.toPlain.remove s p h.last (by omega) u (by omega) (.inr (by omega)),
    fun w => w.2 (.inl rfl),⟨x,by omega,by omega,by rw [eq x (by omega)]⟩,
    fun z b _ _ => by rw [eq z (by omega)]⟩

theorem Core.highMove (s : Size a c) (h : Core a c x r t P)
    (p : P i) (l : a+t≤i) (u : i<2*a-1)
    (d : ∃ y, a+k a c+x≤y ∧ y<2*a-1 ∧ P y ∧ y≠i) :
    ∃ j, a+t≤j ∧ j<2*a-1 ∧ P j ∧ j≠i ∧ 2≤H a c (duo a c P i j) x := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := h.top; have := h.strict; have := h.high
  obtain ⟨y,k,v,q,n⟩ := d
  have e := h.evenB; have g := h.first; unfold U at g; unfold above at e
  rw [Gap.add _ (j:=a+t) (by omega) (by omega),Gap.add _ (l:=a+t)
    (j:=2*a-1) (by omega) (by omega),popfull (l:=2*a-1)
    (fun z l r => by rw [show z=2*a-1 by omega]; exact h.last)] at e
  have o := dPop (a:=a) (c:=c) (l:=a+t) (r:=2*a-1) (by omega) (by omega) v q
  obtain ⟨j,b,w,p',m⟩ := popOther l u (survives (a:=a) (c:=c) p n.symm (by omega))
    (show pop (cut a c P y) (a+t) (2*a-1)%2=0 by omega)
  have nj : y≠j := fun s => p'.2 (.inl s)
  refine ⟨_,b,w,p'.1,m,?_⟩
  have w1 : duo a c P i j y := (duoSame (by omega) (by omega) n nj).mpr q
  have w2 : duo a c P i j (2*a-1) := (duoSame (by omega) (by omega)
    (by omega) (by omega)).mpr h.last
  unfold H
  rw [Gap.add _ (j:=2*a-1) (by omega) (by omega),
    popfull (l:=2*a-1) (by intro z l r; rwa [show z=2*a-1 by omega])]
  have ne : pop (duo a c P i j) (a+NearPass.k a c+x) (2*a-1)≠0 :=
    fun o => popVoid o k v w1
  omega

end
end NearPass.Anchor
