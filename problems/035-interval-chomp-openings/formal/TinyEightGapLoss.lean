import TinyEightGap
namespace Interval.Eight.Regular
open Cube
set_option maxHeartbeats 1200000
variable {a g j x y z w : Nat} {P : Board}

theorem Hole.bridge (lo:31≤a) (o:a%2=1) (b:Hole a g j P)
    (l:7≤z) (u:z<a) (p:P z) (ne:z≠a-2) :
    Play a 8 (mark a g) true (cut a 8 P 6) ∧ Play a 8 (mark a g) true (cut a 8 P z) := by
  have h:=b.stop
  have hg:=b.mode
  obtain ⟨ok,e,r⟩:=farTag lo b.toBase (by omega) u p
  have d:=(b.toBase.extra lo).2 (narrowJ lo b.toBase b.near)
  have w:=(d.2.2.2.2.2 ⟨tag a z,r⟩ e ok).2 (by dsimp;have := bounds lo z; omega)
  change spot g (tag a j) 13 (tag a z) 43 at w
  rw [←sixth lo] at w
  refine extra lo o b.toBase (by omega) l (.inl u) p ?_ b.cap (.inl (by omega)) w
  intro i f
  have m:i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5:=by omega
  rw [and_iff_left (show a+i≠z by omega),and_iff_right f]
  rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;>
    simp [b.zero,b.one,b.two,b.three,b.four,b.five] <;> decide

theorem Hole.lowPlay (lo:31≤a) (o:a%2=1) (b:Hole a g j P)
    (p:P z) (u:z<a ∨ z=a+1) : Play a 8 (mark a g) true (cut a 8 P z) := by
  have h:=b.stop
  have hg:=b.mode
  have l:=b.start
  have d:=(b.toBase.extra lo).2 (narrowJ lo b.toBase b.near)
  by_cases t:z=a+1
  · subst z
    refine (extra lo o b.toBase (y:=6) (by omega) (by omega) (.inr ⟨rfl,.inl rfl⟩)
      p (w:=41) ?_ b.cap (.inl (by omega)) ?_).2
    · intro i f
      rw [and_iff_right f,show (a+i≠a+1)=(i≠1) from propext (by omega)]
      have m:i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5:=by omega
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [b.zero,b.one,b.two,b.three,b.four,b.five] <;> decide
    rw [sixth lo,show tag a (a+1)=14 by have:=bounds lo (a+1);omega]
    exact d.2.2.1
  by_cases r:z=0
  · exact flash lo b.toBase (.inr r) (Or.inl r)
  by_cases e:z=1 ∨ z=4 ∨ z=5 ∨ z=a-2
  · exact b.eval lo e
  by_cases q:z≤3
  · refine (extra lo o b.toBase (y:=z) (z:=4) (by omega) (by omega) (.inl (by omega))
      ((b.row _ (by omega)).mpr (by omega)) (w:=3) ?_ b.cap (.inr ⟨by omega,by omega⟩) ?_).1
    · intro i f
      rw [and_iff_left (show a+i≠4 by omega)]
      have m:i=0 ∨ i=1 ∨ i=2 ∨ i=3 ∨ i=4 ∨ i=5:=by omega
      rcases (show z=2 ∨ z=3 by omega) with rfl|rfl <;>
        rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;>
        simp [b.zero,b.one,b.two,b.three,b.four,b.five] <;> decide
    rw [show tag a 4=4 by simp [tag],show tag a z=z by unfold tag;rw [ite_eq_left (by omega)]]
    rcases (show z=2 ∨ z=3 by omega) with rfl|rfl
    · exact d.1
    exact d.2.1
  by_cases z6:z=6
  · subst z;exact (b.bridge lo o (z:=7) (by omega) (by omega)
      ((b.row _ (by omega)).mpr (by omega)) (by omega)).1
  exact (b.bridge lo o (by omega) (by omega) p (by omega)).2

theorem gapLoss (lo:31≤a) (o:a%2=1) (b:Hole a g j P) : Loss a 8 (mark a g) P := by
  have h:=b.stop
  have hg:=b.mode
  have l:=b.start
  refine .all (b.free lo) ?_
  intro x p
  by_cases q:x<a ∨ x=a+1
  · exact b.lowPlay lo o p q
  by_cases ax:x=a
  · subst x
    have s:=b.toBulk.step lo (by omega) (by omega) (by omega) (by omega)
      p b.five (by omega) (.inl b.roof)
    apply s.quietPlay lo o
    · exact fun u=>u.1.2 (.inl rfl)
    · exact .inr (.inr (.inl
        ⟨(s.low _ (by omega)).mpr ⟨b.one,by omega⟩,fun v=>b.two v.1.1,
         (s.low _ (by omega)).mpr ⟨b.three,by omega⟩⟩))
    exact fun _ v=>False.elim (b.two v.1.1)
  have s:=b.toBulk.step lo (by omega) (by omega) (b.roof x p) (by omega)
    p b.zero ax (.inl b.roof)
  have gone:¬duo a 8 P x a a:= fun u=>u.2 (.inl rfl)
  have two:¬duo a 8 P x a (a+2):=fun u=>b.two u.1.1
  have one:duo a 8 P x a (a+1):=(s.low _ (by omega)).mpr ⟨b.one,by omega⟩
  by_cases e:x=a+3
  · refine .pick s.legal (spare lo o s.next b.near gone one two ?_ ?_ ?_)
    · exact fun u=>u.1.2 (.inl e)
    · exact fun u=>b.four u.1.1
    exact (s.low _ (by omega)).mpr ⟨b.five,by omega⟩
  exact s.quietPlay lo o gone (.inr (.inr (.inl
    ⟨one,two,(s.low _ (by omega)).mpr ⟨b.three,by omega⟩⟩))) (fun _ _ _=>one)

#print axioms gapLoss
end Interval.Eight.Regular
