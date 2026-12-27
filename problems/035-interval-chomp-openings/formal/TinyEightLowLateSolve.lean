import TinyEightLowLateWarm
namespace Interval.Eight.Sunset
open Cube
noncomputable section
variable {a g y b i j k t m n z x u w p q r l :Nat} {P Q:Board}
set_option maxRecDepth 130000
set_option maxHeartbeats 2400000

def earlyZone (a _g x:Nat) := x<a ∨ x=a+1 ∨ x=a+3 ∨ x=a+5

theorem Shape.which (s:Shape a g b y P) (p:goodAt a 8 (Regular.mark a g) P x) :
    earlyZone a g x ∨ ∃ i,i<20 ∧ enabled g b i ∧ x=point a y i := by
  obtain ⟨lo,o,hg,t⟩:=s.range
  by_cases d:earlyZone a g x
  · exact .inl d
  right
  unfold earlyZone at d
  by_cases l:x<2*a-(2*g-3)
  · let i:=x-a
    have e:x=a+i:=by unfold i;omega
    rw [e] at p
    by_cases q:i<8
    · by_cases r:i=6∨i=7
      · exact False.elim (River.small lo o hg (fun z h=>s.full z (by omega)) r p)
      exact False.elim (River.denial lo o hg s.front (fun z h=>s.full z (by omega))
        (by omega:i=0∨i=2∨i=4) p)
    exact False.elim (s.eraseU (by omega) (by omega) p)
  by_cases k:x<2*a+7
  · let i:=x-(2*a-5)
    have r:i<12:=by unfold i;omega
    refine ⟨i,by omega,?_,?_⟩
    · simp [enabled,show i≠12 by omega];unfold i;omega
    rw [point,ite_eq_left r];unfold i;omega
  rcases s.cap _ p.1 with d1|⟨d1,d2⟩
  · by_cases hit:x=2*a+(y-1) ∧ b=2*g-2
    · exact ⟨12,by decide,by simp [enabled,hit.2],hit.1⟩
    have e:x=2*a+(x-2*a):=by omega
    rw [e] at p
    exact False.elim (s.eraseV (by omega:7≤x-2*a) (by omega) (by omega) p)
  let i:=13+(x-(3*a+(y-7)))
  have r:13≤i ∧ i<20:=by unfold i;omega
  refine ⟨i,r.2,by simp [enabled,show 2≤i by omega,show i≠12 by omega],?_⟩
  rw [point,ite_eq_right (by omega),ite_eq_right (by omega)]
  unfold i;omega

theorem Scene.fixedEq (s:Scene a g b y P z) (c:Roof.Basic a g) :
    (∃ x,earlyZone a g x ∧ goodAt a 8 (Regular.mark a g) P x) ↔ pressure g b (z%8192) := by
  obtain ⟨lo,o,hg,t⟩:=s.toShape.range
  rw [pressure,Bool.or_eq_true,Rock.V.existsBit,Bool.or_eq_true,Bool.or_eq_true,Bool.or_eq_true,
    Bool.or_eq_true,←s.regular,←s.final,←s.warmEq c (.inl rfl),←s.warmEq c (.inr (.inl rfl)),←s.warmEq c (.inr (.inr rfl))]
  constructor
  · rintro ⟨x,(l|rfl|rfl|rfl),p⟩
    · by_cases d:x<14
      · exact .inl ⟨x,d,(s.early d).mp p⟩
      right
      by_cases q:x≤a-g
      · exact .inl ⟨x,by omega,q,p⟩
      have k:x=a-1:=by by_cases w:x<a-1;exact False.elim (s.toShape.ends (by omega) w p);omega
      exact .inr (.inl (k ▸ p))
    · exact .inr (.inr (.inr (.inl p)))
    · exact .inr (.inr (.inr (.inr (.inl p))))
    exact .inr (.inr (.inr (.inr (.inr p))))
  rintro (⟨x,l,p⟩|⟨x,l,d,p⟩|p|p|p|p)
  · exact ⟨x,.inl (by omega),(s.early l).mpr p⟩
  · exact ⟨x,.inl (by omega),p⟩
  · exact ⟨_,.inl (by omega:a-1<a),p⟩
  · exact ⟨_,.inr (.inl rfl),p⟩
  · exact ⟨_,.inr (.inr (.inl rfl)),p⟩
  exact ⟨_,.inr (.inr (.inr rfl)),p⟩

theorem Scene.solve (s:Scene a g b y P z) (c:Roof.Basic a g) :
    Loss a 8 (Regular.mark a g) P ↔ (recorded g b).testBit z := by
  induction k:count P (4*a) using Nat.strongRecOn generalizing P z with
  | ind k ih =>
    have step {i} (l:i<20) (e:enabled g b i) (w:z.testBit i) :=
      ih _ (k ▸ dropSize a 8 ((s.read i l).mp w) _ (by have:=s.cap _ ((s.read i l).mp w);have:=s.toShape.range;omega))
        (s.after l e w) rfl
    rw [recursion,rule s.cases s.small s.forced s.clean,←s.fixedEq c]
    constructor
    · rintro ⟨_,deny⟩
      refine ⟨fun ⟨x,_,p⟩=>deny ⟨x,p⟩,?_⟩
      rintro ⟨i,l,e,w,f⟩
      exact deny ⟨_,(s.read i l).mp w,(step l e w).mpr f⟩
    rintro ⟨base,next⟩
    refine ⟨s.toShape.dark,?_⟩
    rintro ⟨x,p⟩
    rcases s.toShape.which p with early|⟨i,l,e,rfl⟩
    · exact base ⟨_,early,p⟩
    have w:=(s.read i l).mpr p.1
    exact next ⟨_,l,e,w,(step l e w).mp p.2⟩

#print axioms Scene.solve

end
end Interval.Eight.Sunset

