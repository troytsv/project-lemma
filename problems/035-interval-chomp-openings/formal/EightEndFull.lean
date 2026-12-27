import EightEnd
import EightHeadNextRead
namespace Interval.Eight.Next.End
open Rim
noncomputable section
variable {a x t : Nat} {P : Board}
set_option maxHeartbeats 1300000

structure Full (a : Nat) (P : Board) : Prop where
  lo : 31≤a
  odd : a%2=1
  f : Closed a P
  fill : ∀ z,z<a→track a z→P z

namespace Full
variable (s : Full a P)
include s

theorem count : pop P 0 a%2=0 := by
  have :=s.lo; have :=s.odd
  rw [popAdd P (j:=a-15) (by omega) (by omega),
    popAdd P (l:=a-15) (j:=a-8) (by omega) (by omega),
    popfull (l:=0) (r:=a-15) (fun z _ u=>s.fill z (by omega) (.inl u)),
    pop0 (l:=a-15) (r:=a-8) (by intro z i j p;have :=s.f.1 z p;unfold track hole at this;omega),
    popfull (l:=a-8) (fun z l u=>s.fill z u (.inr l))]
  omega

theorem marks : pop P (a-8) (a-2)=6 := by
  have :=s.lo
  rw [popfull (fun z l u=>s.fill z (by omega) (.inr l))]
  omega

theorem quiet : ¬Fedge a P := fun m=>by have :=s.marks; have :=m.1;omega

theorem oddGround (w : goodAt a 8 (Fedge a) P x) (u : x<a) :
    pop (cut a 8 P x) 0 a%2=1 := by
  have :=s.count
  have :=dPop (a:=a) (c:=8) (by omega) (Nat.zero_le _) u w.1
  omega

theorem middle (l:7≤x) (u:x<a-15) : ¬goodAt a 8 (Fedge a) P x := by
  intro w
  have lo:=s.lo
  have p : cut a 8 P x 0:=⟨s.fill _ (by omega) (.inl (by omega)),by unfold D;omega⟩
  have e (z) (q:duo a 8 P x 0 z) : z<a:=by
    have :=q.1.2;have :=q.2;unfold D at *;omega
  refine (recursion.mp w.2).2 ⟨_,p,(nest lo
    (Front.cutAt (Front.cutAt s.f (Nat.zero_le x)) (Nat.zero_le 0))
    (fun z q=>by have := e z q;omega)).mpr ⟨?_,?_,?_⟩⟩
  · intro m
    have h:=m.1
    rw [cPop (by omega) (.inl (by omega)),cPop (by omega) (.inl (by omega)),s.marks] at h
    omega
  · have :=s.oddGround w (by omega)
    have :=dPop (a:=a) (c:=8) (l:=0) (r:=a) (by omega) (by omega) (by omega) p
    omega
  rw [pop0 (by intro z l u q;have :=e z q;omega)]

theorem high (w:goodAt a 8 (Fedge a) P x) (l:a-8≤x) (u:x<a-2) : x=a-6 := by
  have :=s.lo
  by_cases e:x=a-6
  · exact e
  exfalso
  refine (recursion.mp w.2).1 ⟨?_,.inl ⟨s.fill _ (by omega) (.inr (by omega)),by unfold D;omega⟩⟩
  have :=s.marks
  have :=dPop (a:=a) (c:=8) (by omega) l u w.1
  omega

/-- The low move at t clears everything above the first t upper labels.
It retains every one of these labels and leaves the mark unchanged. -/
theorem before (w : goodAt a 8 (Fedge a) P x) (l:a-6≤x) (u:x<a)
    (b:6≤t) (v:t<a-15) : pop P a (a+t)%2=1 := by
  have lo:=s.lo
  have p : cut a 8 P x t:=⟨s.fill _ (by omega) (.inl v),by unfold D;omega⟩
  have cap (z) (q : duo a 8 P x t z) : z<a+t:=by
    have :=q.1.2;have :=q.2;unfold D at *;omega
  apply Classical.byContradiction
  intro no
  refine (recursion.mp w.2).2 ⟨_,p,(nest lo
    (Front.cutAt (Front.cutAt s.f (Nat.zero_le x)) (Nat.zero_le t))
    (fun z q=>by have :=cap z q;omega)).mpr ⟨?_,?_,?_⟩⟩
  · intro m
    apply (recursion.mp w.2).1
    refine ⟨?_,m.2.imp (fun k=>k.1) ?_⟩
    · have h:=m.1
      rw [cPop (by omega) (.inl (by omega))] at h
      exact h
    change (cut a 8 (cut a 8 P x) t (a-8) ↔ ¬cut a 8 (cut a 8 P x) t (a-7)) → _
    rw [show cut a 8 (cut a 8 P x) t (a-8) ↔ cut a 8 P x (a-8) from and_iff_left (by unfold D;omega),
      show cut a 8 (cut a 8 P x) t (a-7) ↔ cut a 8 P x (a-7) from and_iff_left (by unfold D;omega)]
    exact id
  · have :=s.oddGround w u
    have :=dPop (a:=a) (c:=8) (l:=0) (r:=a) (by omega) (by omega) (by omega) p
    omega
  rw [popAdd _ (j:=a+t) (by omega) (by omega),
    pop0 (l:=a+t) (by intro z k _ q;have :=cap z q;omega),Nat.add_zero,
    popEq (Q:=P) (by intro z i j;exact ⟨fun q=>q.1.1,fun q=>⟨⟨q,by unfold D;omega⟩,by unfold D;omega⟩⟩)]
  omega

theorem vacant (w : goodAt a 8 (Fedge a) P x) (l:a-6≤x) (u:x<a) :
    pop P (a+6) (a+(a-16))=0 := by
  have :=s.lo
  apply pop0
  intro z i j p
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega:a≤z)
  have e:=s.before w l u (t:=t) (by omega) (by omega)
  have h:=s.before w l u (t:=t+1) (by omega) (by omega)
  rw [←Nat.add_assoc,pop,bit1 p,ite_eq_left (by omega:a≤a+t)] at h
  omega

end Full
end
end Interval.Eight.Next.End
