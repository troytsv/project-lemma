import NearLineMiddleAnchorGapReturn
namespace NearPass.Anchor.Gap
open Interval NearRim Band Hall Pen
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q : Board}
set_option maxHeartbeats 1000000

structure Crown (a c h e l v : Nat) (P : Board) : Prop where
  odd : h%2=1
  high : h≤e
  before : l<h
  stock : e≤c-3
  oe : e%2=1
  edge : P (a+e)
  shifted : pairs P (a+1) (a+e)
  aligned : pairs P (a+(e+1)) (a+(c-2))
  left : ∀ i,i<h → i≠l → P (2*a+i)
  gap : ¬P (2*a+h)
  right : pairs P (2*a+(h+1)) (2*a+(c-2))

theorem Crown.copy (s : Size a c) (f : Crown a c h e l v P)
    (g : Changes a c P Q) : Crown a c h e l v Q := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.odd;have := f.high;have := f.stock;have := f.oe
  refine ⟨f.odd,f.high,f.before,f.stock,f.oe,(g.low _ (by omega)).mpr f.edge,?_,?_,
    fun i u w=>(g.row _ (by omega)).mpr (f.left i u w),
    fun p=>f.gap ((g.row _ (by omega)).mp p),?_⟩
  · apply f.shifted.byEq (by omega)
    intro z d t;obtain ⟨i,rfl⟩:= Nat.exists_eq_add_of_le (show a≤z by omega)
    exact g.low _ (by omega)
  · apply f.aligned.byEq (by omega)
    intro z d t;obtain ⟨i,rfl⟩:= Nat.exists_eq_add_of_le (show a≤z by omega)
    exact g.low _ (by omega)
  apply f.right.byEq (by omega)
  intro z d t;obtain ⟨i,rfl⟩:= Nat.exists_eq_add_of_le (show 2*a≤z by omega)
  exact g.row _ (by omega)

theorem Crown.reply (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (tl : TwoRowsLaw a c) (ol : OriginLaw a c)
    (n : Node a c l v P) (f : Crown a c h e l v P)
    (start : l<w) (up : w≤c-2)
    (low : U a P w%2=0) (high : H a c P w%2=0)
    (hole : w=l+1 ∨ ¬P (a+(w-1))) : won a c (cut a c P (2*a-1)) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd; have ke : k a c = a+1-c := rfl
  have := f.odd;have := f.high;have := f.stock;have := f.oe;have := f.before;have := n.odd
  apply returnArc s ll hl tl ol n.toFrame n.roof n.odd n.top start up n.eb (n.last s)
    (fun i u=>n.row i (.inl u)) low high (f.left (l+1) (by omega) (by omega))
    (by omega) (by omega) n.c0 n.front (by omega) n.hole (.inl rfl)
  · rcases hole with z|z
    · exact .inl z.symm
    exact .inr (.inr (.inr (fun p=>z (Hall.forced s n.toFrame p (by omega) (by omega) (by omega) (by omega)))))
  refine ⟨2*a+h,by omega,by omega,by omega,?_,fun p=>f.gap p.1.1,?_⟩
  · intro i b u t;rw [duoBefore (by omega) (by omega),duoBefore (by omega) (by omega)]
    obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (show 2*a≤i by omega)
    rw [Nat.add_assoc]
    constructor
    · rintro ⟨p,d,m⟩
      have j : i≠l := fun j=>n.hole (j ▸ p)
      exact ⟨f.left _ (by omega) (by omega),by omega,by omega⟩
    rintro ⟨p,d,m⟩;exact ⟨f.left _ (by omega) (by omega),by omega,by omega⟩
  rw [Nat.add_assoc]
  intro i b u t;rw [duoSame (by omega) (by omega) (by omega) (by omega),
    duoSame (by omega) (by omega) (by omega) (by omega)]
  by_cases j : i<2*a+(c-2)
  · exact f.right _ b j t
  exact n.extra _ (by omega) u (by omega)

end
end NearPass.Anchor.Gap
