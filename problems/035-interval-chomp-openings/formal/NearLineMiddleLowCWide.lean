import NearLineMiddleLowCEven
namespace NearPass.LowC
open NearPass.Band
open Interval NearRim Hall Guarded
noncomputable section
variable {a c x y z i j r m b : Nat} {t l v : Nat} {P Q : Board} {I : Mark}

set_option maxHeartbeats 1000000


structure Wide (a c r : Nat) (P : Board) : Prop extends Frame a c P where
  bound : ∀ z, P z → z<2*a+k a c
  pos : 0<r
  le : r<c-2
  odd : r%2=1
  before : ∀ i, i<r → P (2*a+i)
  hole : ¬P (2*a+r)
  low : ∀ i, i<c-2 → P (a+i)
  last : P (2*a-1)
  prev : P (2*a-2)
  nb : above a P%2=1
  nc : T a P (c-2)%2=1
  tail : pairs P (2*a+(c-2)) (2*a+k a c)

def WithTail (a c : Nat) (P : Board) := ∃ r, Wide a c r P

theorem Wide.loCount (s : Size a c) (u : Wide a c r P) : U a P (c-2)%2=0 := by
  have := s.even; have := s.offset
  unfold U
  rw [popfull (by intro z l v; rw [←Nat.add_sub_of_le l]; exact u.low _ (by omega))]
  omega

theorem Wide.cTotal (s : Size a c) (u : Wide a c r P) : T a P a%2=1 := by
  have := s.width; have := s.offset; have := s.even; have := s.odd
  have v := u.tail.even (by unfold k; omega)
  have n := u.nc; unfold T at n ⊢
  rw [Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega),
    Gap.add _ (l:=2*a+(c-2)) (j:=2*a+k a c) (by unfold k; omega) (by unfold k; omega),
    pop0 (l:=2*a+k a c) (by intro i j _ pi;have := u.bound _ pi; omega)]
  omega

theorem Wide.lowB (s : Size a c) (pr : ProtectedLaw a c) (u : Wide a c r P)
    (l : i<c-2) (p : P (a+i)) : ¬Loss a c off (cut a c P (a+i)) := by
  have := s.width; have := s.offset; have := u.le
  let Q : Board := fun z => P z ∧ z<2*a+(c-2)
  have f : Frame a c Q := by
    refine ⟨⟨fun _ p => u.field.1 _ p.1,by intro z l; omega,?_⟩,fun j v p =>
      ⟨u.base j v p,by omega⟩⟩
    intro y q x b d
    exact ⟨u.field.2.2 y q.1 x b d,by have := q.2; unfold D at d; omega⟩
  have eq : cut a c Q (a+i)=cut a c P (a+i) := by
    funext z; apply propext
    refine ⟨fun t => ⟨t.1.1,t.2⟩,fun t => ⟨⟨t.1,?_⟩,t.2⟩⟩
    have h := u.bound z t.1; unfold k at h; unfold cut D at t; omega
  have nb : above a Q=above a P := popEq (fun _ _ r => and_iff_left (by omega))
  have lo : U a Q (c-2)=U a P (c-2) := popEq (fun _ _ r => and_iff_left (by omega))
  have tc : T a Q a=T a P (c-2) := by
    unfold T; rw [Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega),
      pop0 (l:=2*a+(c-2)) (by intro z l _ v; have := v.2; omega),Nat.add_zero]
    exact popEq (fun _ _ r => and_iff_left r)
  have h : Loss a c off Q := by
    refine pr.odd f (fun _ p => p.2) u.pos (by omega) u.odd
      (fun j h => ⟨u.before j h,by omega⟩) (fun t => u.hole t.1) (by rw [tc,u.nc])
      (by rw [nb,u.nb]) (by rw [lo,u.loCount s]) ⟨u.last,by omega⟩ ⟨u.prev,by omega⟩ ?_
    intro j l v _ mn
    have t : j=r := Nat.le_antisymm (Nat.le_of_not_lt (fun e =>
      mn r (by omega) e ⟨u.low _ u.le,by omega⟩)) l
    rw [t,u.odd]
  rw [←eq]
  exact fun w => done (show Q (a+i) from ⟨p,by omega⟩) w h

theorem Wide.afterC (s : Size a c) (u : Wide a c r P)
    (l : 0<x) (v : x<c-2) (p : P (2*a+x)) : Answer a c (WithTail a c) (cut a c P (2*a+x)) := by
  have := s.width; have := s.offset; have := s.odd; have := s.even; have := u.odd; have := u.le
  obtain ⟨y,b,q,ne,bl,br,bodd,before,hole⟩ :
      ∃ y b, P (2*a+y) ∧ y≠x ∧ 0<b ∧ b<c-2 ∧ b%2=1 ∧
      (∀ i, i<b → P (2*a+i) ∧ i≠x ∧ i≠y) ∧ (b=x ∨ b=y ∨ b=r) ∧ y<c-2 := by
    by_cases j : x<r
    · obtain ⟨y,t,ylt,yt,d,e,eq⟩ := adj j (.inr l)
      exact ⟨y,t,u.before _ ylt,yt,by omega,by omega,by omega,
        fun i h => ⟨u.before _ (by omega),by omega,by omega⟩,by omega⟩
    have m : pop P (2*a+r) (2*a+(c-2))%2=0 := by
      have z := u.nc; unfold T at z
      rw [Gap.add _ (j:=2*a+r) (by omega) (by omega),
        popfull (r:=2*a+r) (by intro i l r; rw [←Nat.add_sub_of_le l]; exact u.before _ (by omega))] at z
      omega
    obtain ⟨y,d,e,q,ne⟩ := popOther (by omega) (by omega) p m
    exact ⟨y-2*a,r,by rwa [Nat.add_sub_of_le (by omega : 2*a≤y)],by omega,u.pos,u.le,u.odd,
      fun i h => ⟨u.before _ h,by omega,by omega⟩,by omega⟩
  obtain ⟨j,k'⟩ := hole
  let Q := duo a c P (2*a+x) (2*a+y)
  have ct : T a Q (c-2)+2=T a P (c-2) :=
    duoCount p q (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  have n : above a Q=above a P := Eq.trans (cPop (by omega) (by omega)) (cPop (by omega) (by omega))
  have := u.nc
  refine .inr ⟨_,survives q (by omega) (by omega),b,duoFrame u.toFrame (by omega) (by omega),
    fun _ t => u.bound _ t.1.1,bl,br,bodd,?_,?_,?_,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.last,
    (duoSame (by omega) (by omega) (by omega) (by omega)).mpr u.prev,
    n.symm ▸ u.nb,?_,?_⟩
  · intro i g; obtain ⟨t,_,_⟩ := before i g
    exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr t
  · intro g
    have eq : b=r := by unfold cut D at g; omega
    exact u.hole (eq ▸ g.1.1)
  · intro i g; exact (duoSame (by omega) (by omega) (by omega) (by omega)).mpr (u.low i g)
  · change T a Q (c-2)%2=1; omega
  exact u.tail.byEq (by unfold k; omega) (by
    intro z a1 a2; unfold k at a2; exact duoSame (by omega) (by omega) (by omega) (by omega))

end
end NearPass.LowC
