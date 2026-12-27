module

public import Lemma034.Prefixes

@[expose] public section

namespace Chomp.Chain.Arena
open Coin Numbers Box Series

variable {K : Arena} {A W : Pool} {h k d i : Nat} {s u : Bool}

theorem Plain.flipCheck (q : K.Plain W A d) (g : h<2*K.m)
    (p : k<2*K.m) (t : K.live W (check k s u)) :
    K.up (K.after W (ask h)) (check k s u) ↔
      ((u=false ∧ ¬A (K.endAt k s)) ↔ ¬k=h) := by
  rw [face (a:=check k s u) (b:=ask h) p g (by simp) (q.ready h g),
    q.status k p s u t]
  rfl

theorem Plain.someCheck (q : K.Plain W A d) (g : h<2*K.m) (a : h%2=d)
    {x : Coin} (p : K.valid x) (t : K.live (K.after W (ask h)) x)
    (u : K.up (K.after W (ask h)) x) : ∃ j s b,x=check j s b := by
  have e := (still p (b:=ask h) g W).mp t
  cases x with
  | check j s v => exact ⟨j,s,v,rfl⟩
  | play i =>
    have w := q.set i p ((q.shown i p).mp e.1)
    exact ((switched p (b:=ask h) g e.2 (q.ready h g) trivial).mp u w).elim
  | ask j =>
    have w := (face p (b:=ask h) g e.2 (q.ready h g)).mp u
    rw [q.lit j p] at w
    change (j%2=d ↔ ¬j%2=h%2) at w
    omega

theorem Plain.spent (q : K.Plain W A d) (g : h<2*K.m)
    (p : k<2*K.m) (r : ¬A (K.endAt k s)) (w : K.live W (check k s u)) :
    K.Twins (K.after W (ask h)) k s := by
  have l (b : Bool) := q.together k p s u b w
  refine ⟨p,fun t => r ((q.shown _ (endOk p s)).mp t.1),
    fun b => (still (K:=K) (a:=check k s b) (b:=ask h) p g W).mpr ⟨l b,by simp⟩,?_⟩
  rw [q.flipCheck g p (l false),q.flipCheck g p (l true)]
  simp [r]

theorem Plain.challenged (q : K.Plain W A d) (g : h<2*K.m) (a : h%2=d)
    (r : ∀ s,¬ A (K.endAt h s)) : K.game.cold (K.after W (ask h)) := by
  apply paired
  intro x p t v
  obtain ⟨k,s,u,rfl⟩ := q.someCheck g a p t v
  refine ⟨k,s,u,rfl,q.spent g p ?_ t.1⟩
  intro w
  have l := (q.flipCheck g p t.1).mp v
  by_cases b : k=h
  · subst k; exact r s w
  · exact (l.mpr b).2 w

theorem Plain.answer (q : K.Plain W A d) (g : h<2*K.m) (a : h%2=d)
    (r : A (K.endAt h s)) : ¬K.game.cold (K.after W (ask h)) := by
  let X := K.after W (ask h)
  let f := check h s true
  have p : K.valid f := g
  have w : K.live X f := (still p (b:=ask h) g W).mpr ⟨q.intact h g s r true,by simp [f]⟩
  have l : K.up X f := (q.flipCheck g g (q.intact h g s r true)).mpr (by simp)
  rw [K.move]
  intro bad
  apply bad
  refine ⟨f,p,w,l,paired ?_⟩
  intro x v b o
  obtain ⟨t,e⟩ := (still v p X).mp b
  have y : ∃ k z u,x=check k z u := by
    cases x with
    | check k z u => exact ⟨k,z,u,rfl⟩
    | play i =>
      have m := (sameFace v p e w (by simp [f,on])).mp o
      obtain ⟨_,_,_,z⟩ := q.someCheck g a v t m
      cases z
    | ask k =>
      have ne : h≠k := fun h' => (still v (b:=ask h) g W).mp t |>.2 (h' ▸ rfl)
      have m := (sameFace v p e w ne).mp o
      obtain ⟨_,_,_,z⟩ := q.someCheck g a v t m
      cases z
  obtain ⟨k,z,u,rfl⟩ := y
  have n : ¬A (K.endAt k z) := by
    intro m
    have c := (q.flipCheck g v t.1)
    have b := (face v p e w).mp o
    change (K.up (K.after W (ask h)) (check k z u) ↔ ¬k=h) at b
    rw [c] at b
    by_cases x : k=h
    · subst k; simp [m] at b
    · simp [x,m] at b
  have tw := q.spent g (s:=z) (u:=u) v n t.1
  have diff (c : Bool) : check k z c≠f := by
    unfold f
    intro j
    cases j
    exact n r
  refine ⟨k,z,u,rfl,v,fun y => tw.gone y.1,
    fun c => (still (a:=check k z c) v p X).mpr ⟨tw.here _,diff c⟩,?_⟩
  rw [face (a:=check k z false) v p (diff false) w,
    face (a:=check k z true) v p (diff true) w,tw.one]
  change (¬K.up X (check k z true) ↔ ¬k=h) ↔ ¬(K.up X (check k z true) ↔ ¬k=h)
  by_cases t : k=h <;> simp [t]

end Chomp.Chain.Arena
