import StrandCradle

namespace Interval.Strand
open Reply
variable {a c x i : Nat} {P : Board}
set_option maxHeartbeats 1500000
def cents (a c i x : Nat) :=
   (3≤x ∧ x<i) ∨ (a+3≤x ∧ x<a+i) ∨
   (i+1≤x ∧ x<c-2) ∨ (2*a-c+1+i≤x ∧ x<2*a-2)
def shifts (a c i x : Nat) :=
   band 3 i x ∨ band (a+3) (a+i) x ∨
   band (i+1) (c-2) x ∨ band (2*a-c+1+i) (2*a-2) x

theorem centsFrame (q : Entry a c i) :
    Frame a c (core a c) (cents a c i) (shifts a c i) := by
  have sub : ∀ z, shifts a c i z → leads a c i z := by
    intro z h;unfold shifts at h;unfold leads;grind
  refine ⟨fun _ h => .inl h,?_,?_,?_,fun _ v _ h => touch q v (sub _ h),
    fun _ v _ h => keep q v (sub _ h),fun _ v _ h => lands q (sub _ v) (sub _ h)⟩
  all_goals obtain ⟨⟨_,_,_⟩,_,_,_⟩ := q
  · intro x h;unfold cents at h;unfold core anchor;omega
  · intro x h;rcases h with t|t|t|t <;> obtain ⟨u,p,d⟩ := closeBand t (by omega) <;>
      exact ⟨u,by unfold shifts;grind,d⟩
  intro x h;unfold shifts band at h;unfold cents;omega

theorem Cradle.twin (s : Size a c) (g : Cradle a c P) :
    Loss a c (mark a) (duo a c P (1) (2)) := by
  have :=s.line;have :=s.bound;have :=s.even
  
  refine (Right.border s).sealWith s
    ((Reply.action s).done (u:=7193) check16 (by decide)) (cutBound ..) ?_ ?_
  · intro z;rw [mask16_7193 s,g.regular (by
      intro w k;unfold midRing capRing at k;unfold Gone D;omega)]
    unfold Right.loose baseRing Gone D;omega
  intro z;rw [mask16_7193 s];unfold Right.pins;omega
#print axioms Cradle.twin

theorem Cradle.first (s : Size a c) (g : Cradle a c P) :
    Loss a c (mark a) (duo a c P (3) (a)) := by
  have :=s.line;have :=s.bound;have :=s.even
  have e : Entry a c 3 := ⟨s,by omega,by omega,rfl⟩
  refine (centsFrame e).sealWith s
    ((Center.action s).done (u:=31823) check15 (by decide)) (cutBound ..) ?_ ?_
  · intro z;rw [mask15_31823 s,g.regular (by
      intro w k;unfold midRing capRing at k;unfold Gone D;omega)]
    unfold cents baseRing Gone D;omega
  intro z;rw [mask15_31823 s];unfold core anchor;omega
#print axioms Cradle.first

theorem Cradle.odd (s : Size a c) (g : Cradle a c P) (e : Entry a c i) :
    Loss a c (mark a) (duo a c P (i) (a-1)) := by
  have :=s.line;have :=s.bound;have :=s.even
  have :=e.left;have :=e.right;have :=e.odd
  refine (centsFrame e).sealWith s
    ((Center.action s).done (u:=27735) check15 (by decide)) (cutBound ..) ?_ ?_
  · intro z;rw [mask15_27735 s,g.regular (by
      intro w k;unfold midRing capRing at k;unfold Gone D;omega)]
    unfold cents baseRing Gone D;omega
  intro z;rw [mask15_27735 s];unfold core anchor;omega
#print axioms Cradle.odd

theorem Cradle.even (s : Size a c) (g : Cradle a c P) (l : 4≤i) (r : i+2≤c) (p : i%2=0) :
    Loss a c (mark a) (duo a c P (i) (a-1)) := by
  have :=s.line;have :=s.bound;have :=s.even
  
  refine (Even.border s l r p).sealWith s
    ((Reply.action s).done (u:=27735) check16 (by decide)) (cutBound ..) ?_ ?_
  · intro z;rw [mask16_27735 s,g.regular (by
      intro w k;unfold midRing capRing at k;unfold Gone D;omega)]
    unfold Even.loose baseRing Gone D;omega
  intro z;rw [mask16_27735 s];unfold Even.pins;omega
#print axioms Cradle.even
end Interval.Strand
