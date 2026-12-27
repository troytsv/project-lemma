import UpperPassPack
namespace UpperPass
open Interval Rim Rim.Fans
noncomputable section
variable {a c k m x y z i j l r e t u v : Nat} {P Q : Board}

structure Fresh (a c k m : Nat) (P : Board) : Prop extends Edge a c k m P where
  wholeB : ∀ t, a≤t → t<2*a → P t
  wholeC : ∀ t, 2*a≤t → t<2*a+k+1 → P t

structure Input (a c k m : Nat) (P : Board) : Prop extends Fresh a c k m P where
  strip : ∀ t, 3*a+k+3≤t+2*m → t<3*a+k-2 → P t

theorem input (s : Frame a c k m)
    (h : Frozen a c (second a c) (2*a+k+1) (initial a c) P) : Input a c k m P := by
  have := s.arith
  have q (t) (l : a-1≤t) (u : t<2*a+k+1) := h.1.2.1 t u (.inr l)
  exact ⟨⟨⟨⟨s,⟨h.1.1,by omega,h.1.2.2⟩,fun t l => h.1.2.1 _ (by omega) (.inl l),
    q _ (by omega) (by omega),fun t l => q _ (by omega) (by omega),
    fun t l => q _ (by omega) (by omega)⟩,fun t l => q _ (by omega) (by omega),
    fun t l => q _ (by omega) (by omega)⟩,fun t l r => q _ (by omega) (by omega),
    fun t l r => q _ (by omega) r⟩,fun t l r => h.2 _ (.inr (by omega))
    (by rintro ⟨i,u,g⟩; unfold initial hole at u; omega)⟩

theorem Fresh.late (s : Fresh a c k m P) (l : 2*a+k+1≤x) :
    Fresh a c k m (cut a c P x) := by
  have := s.s.arith
  exact ⟨s.toEdge.take (by omega) (.inr (by omega)),
    fun t u v => ⟨s.wholeB t u v,by unfold D; omega⟩,
    fun t u v => ⟨s.wholeC t u v,by unfold D; omega⟩⟩

theorem Fresh.high (s : Fresh a c k m P) : High a c P := by
  have := s.s.arith
  exact fun i l r => s.wholeB _ (by omega) (by omega)

theorem Fresh.calm (s : Fresh a c k m P) : Calm a c m P := by
  have := s.s.arith
  intro i l u v
  have e : Fans.low a i P=i := lowFull fun t h => s.wholeB _ (by omega) (by omega)
  rw [allWindow s.s (e:=k+1) (fun j d => s.wholeC _ (by omega) (by omega)) (by omega) (by omega)]
  omega

theorem Fresh.after (s : Fresh a c k m P) (l : k≤i) (r : i≤k+4) :
    Band a c k m (cut a c P (a+i)) := by
  have := s.s.arith
  have h := s.high.cut s.s (x:=a+i) (by omega) (.inl (by omega))
  exact ⟨s.toEdge.take (by omega) (.inl (by omega)),⟨i,l,r,fun p => p.2 (.inl rfl)⟩,
    fun i l r => h i l (by omega),h.aligned s.s,fun _ => h⟩

theorem Fresh.tip (s : Fresh a c k m P) : Tip a c k m (cut a c P (2*a-1)) := by
  have := s.s.arith
  exact ⟨s.toEdge.take (by omega) (.inl (by omega)),fun t l v =>
    ⟨s.wholeB t l (by omega),by unfold D; omega⟩,fun p => p.2 (.inl rfl)⟩

theorem frontCell (s : Frame a c k m) (l : i<3) :
    board a c k P i ↔ P (2*a+k+1+i) := by
  have := s.arith
  exact and_iff_right (.inl (by omega))

theorem backCell (s : Frame a c k m) (l : i<6) :
    board a c k P (a-3+i) ↔ P (3*a+k-2+i) := by
  have := s.arith
  unfold board slide
  rw [and_iff_right (show initial a c (a-3+i) from .inr (by omega)),
    show 2*a+k+1+(a-3+i)=3*a+k-2+i by omega]

theorem Input.center (h : Input a c k m P) :
    pop P (left a k m) (right a k)%2=1 ↔ ¬P (3*a+k-2) := by
  have := h.s.arith
  unfold left right
  rw [show 3*a+k-1=3*a+k-2+1 by omega,pop,ite_eq_left (by omega : 3*a+k+4-m≤3*a+k-2),
    popfull (fun t l r => h.strip t (by omega) r)]
  rcases digit P (3*a+k-2) with ⟨v,w⟩|⟨v,w⟩ <;> simp [v,w] <;> omega

end
end UpperPass
