import TinyEightPair
namespace Interval.Eight.Regular
open Cube
set_option maxHeartbeats 650000
variable {a g j x y z w : Nat} {P : Board}

theorem farTag (lo:31≤a) (b:Base a g j P) (r:6≤z) (u:z<a) (p:P z) :
    (tag a z=13 ∨ tag a z≠tag a j) ∧ 6≤tag a z ∧ tag a z<14 := by
  have sj:=bounds lo j
  have sz:=bounds lo z
  have jl:=b.start
  have ne:=(b.row _ u).mp p
  omega

theorem sixth (lo:31≤a) : tag a 6=13:=by unfold tag;rw [ite_eq_right (by omega),ite_eq_left (by omega)]

theorem spare (lo:31≤a) (o:a%2=1) (b:Small a g j P) (l:a-4≤j)
    (n:¬P a) (i:P (a+1)) (q:¬P (a+2)) (r:¬P (a+3)) (v:¬P (a+4)) (f:P (a+5)) :
    Loss a 8 (mark a g) P := by
  have h:=b.start
  have t:=b.stop
  have mode:=b.mode
  refine .all (clear lo b.toBase (.inr n)) ?_
  intro x p
  by_cases ax:x<a
  · by_cases low:x≤a-6
    · exact shortEnd lo o b.toBase b.roof n (fun _ _ _=>i) low p
    obtain ⟨ok,e,u⟩:=farTag lo b.toBase (by omega) ax p
    have d:=(b.toBase.extra lo).2 (narrowJ lo b.toBase l)
    have wt:=(d.2.2.2.2.2 ⟨tag a x,u⟩ e ok).1
    change spot g (tag a j) 13 (tag a x) 34 at wt
    rw [←sixth lo] at wt
    have k:under a 6 34 P:=by
      intro z hz
      have m:z=0 ∨ z=1 ∨ z=2 ∨ z=3 ∨ z=4 ∨ z=5:=by omega
      rcases m with rfl|rfl|rfl|rfl|rfl|rfl <;> simp [n,i,q,r,v,f] <;> decide
    apply (extra lo o b.toBase (y:=6) (z:=x) (by omega) (by omega) (.inl ax) p
      ?_ b.cap (.inl (by omega)) wt).2
    intro z hz
    rw [and_iff_left (show a+z≠x by omega)]
    exact k z hz
  obtain ⟨y,ly,uy,py,ne,rel⟩ :
      ∃ y,a≤y ∧ y<a+j ∧ P y ∧ x≠y ∧ (x=a+1 ∨ y=a+1):=by
    by_cases e:x=a+1
    · exact ⟨a+5,by omega,by omega,f,by omega,.inl e⟩
    exact ⟨a+1,by omega,by omega,i,e,.inr rfl⟩
  have s:=b.toBulk.step lo (by omega) ly (b.roof _ p) uy p py ne (.inl b.roof)
  have one:¬duo a 8 P x y (a+1):=by rw [s.low _ (by omega)];omega
  apply s.quietPlay lo o
  · exact fun k=>n k.1.1
  · exact .inl ⟨one,fun k=>q k.1.1,fun k=>r k.1.1⟩
  · exact fun _ k=>False.elim (q k.1.1)

end Interval.Eight.Regular
