import TinyEightSignals

namespace Interval.Eight.Regular
open Cube
set_option maxHeartbeats 1000000
variable {a j y z d g : Nat} {P : Board}

def alert (a g j y:Nat) : Prop :=
  y=0 ∨ y=1 ∨ y=3 ∨ y=5 ∨ y=a-2 ∨ (g=4 ∧ y=a-3 ∧ j≠a-4)

theorem flash (lo:31≤a) (b:Base a g j P) (p:rich a P ∨ y=0)
    (v:alert a g j y) : Play a 8 (mark a g) true (cut a 8 P y) := by
  have l:=b.ok lo
  have hg:=b.mode
  have h:=b.start
  have v':flashes g (tag a j) (tag a y) := by
    have t:=bounds lo j
    have u:=bounds lo y
    unfold alert at v;unfold flashes;omega
  have d:=fireCheck ⟨g-3,by omega⟩ ⟨tag a j,by unfold valid at l;omega⟩
  simp only [show 3+(g-3)=g by omega] at d
  have vz : y<a ∧ y≠8 := by unfold alert at v;omega
  refine .exit ((signals lo hg (d l ⟨tag a y,by unfold flashes at v';omega⟩ v') ?_ ?_ ?_).mpr rfl)
  · exact ⟨(b.row _ (by omega)).mpr (by omega),by unfold D;omega⟩
  · intro i t
    have e:cell a i<a:=by unfold cell;split <;> omega
    rw [cut,b.row _ e]
    have q:¬D a 8 y (cell a i) ↔ cell a i≠y:=by unfold D;omega
    rw [q]
    exact and_congr (not_congr (tag_slot lo _ _ t)) (not_congr (tag_slot lo _ _ t))
  intro i t
  dsimp only
  rw [cut,Nat.testBit_two_pow_sub_one,decide_eq_true_eq]
  have k:=bounds lo y
  constructor
  · rintro ⟨_,c⟩
    unfold D at c;omega
  intro c
  refine ⟨?_,by unfold D;omega⟩
  rcases p with u|r
  · exact u _ t
  omega

theorem answer (lo:31≤a) (o:a%2=1) (b:Base a g j P)
    (f:fit a g j y z d) (cap:∀ x,P x → x<a+j ∨ 2*a+(j-7)≤x ∧ x<2*a+j)
    (u:rich a P ∧ d≠0 ∨ ¬P a ∧ d=0 ∧ z≤a-6) :
    Loss a 8 (mark a g) (duo a 8 P y z) := by
  apply finish lo o f
  unfold fit at f
  have yb:y≤6 ∧ y<a:=by omega
  constructor
  · intro i t
    rw [duo,cut,cut,b.row _ t]
    unfold D
    omega
  intro i t
  rw [duo,cut,cut]
  constructor
  · rintro ⟨⟨p,h⟩,v⟩
    have bound:=cap i p
    unfold D at h v
    rcases u with ⟨_,d⟩|⟨yes,d,hz⟩
    · omega
    have : i≠a:=by intro w;exact yes (w ▸ p)
    omega
  rintro ⟨q,r⟩
  have p:P i:=by
    obtain ⟨v,_⟩:=u.resolve_right (by rintro ⟨_,h⟩;omega)
    rw [show i=a+(i-a) by omega]
    exact v _ (by omega)
  refine ⟨⟨p,by unfold D;omega⟩,by unfold D;omega⟩

theorem reply (lo:31≤a) (o:a%2=1) (b:Base a g j P)
    (f:fit a g j y z d) (cap:∀ x,P x → x<a+j ∨ 2*a+(j-7)≤x ∧ x<2*a+j)
    (u:rich a P ∧ d≠0 ∨ ¬P a ∧ d=0 ∧ z≤a-6) :
    Play a 8 (mark a g) true (cut a 8 P y) ∧
    Play a 8 (mark a g) true (cut a 8 P z) := by
  have r:=answer lo o b f cap u
  unfold fit at f
  have h : ∀ i,i=y ∨ i=z → P i := by
    intro i q
    by_cases t:i<a
    · exact (b.row _ t).mpr (by omega)
    obtain ⟨v,_⟩:=u.resolve_right (by rintro ⟨_,h⟩;omega)
    rw [show i=a+1 by omega]
    exact v 1 (by decide)
  refine ⟨.pick (x:=z) ⟨h z (.inr rfl),by unfold D;omega⟩ r,
    .pick (x:=y) ⟨h y (.inl rfl),by unfold D;omega⟩ ?_⟩
  have k:duo a 8 P y z=duo a 8 P z y:=by
    funext w;apply propext;unfold duo cut
    exact ⟨fun ⟨⟨p,q⟩,r⟩=>⟨⟨p,r⟩,q⟩,fun ⟨⟨p,q⟩,r⟩=>⟨⟨p,r⟩,q⟩⟩
  rw [k] at r
  exact r
end Interval.Eight.Regular
