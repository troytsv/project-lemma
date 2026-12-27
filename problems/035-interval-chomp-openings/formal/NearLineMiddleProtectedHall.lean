import NearLineMiddleProtectedColumnOdd
namespace NearPass.Guarded.Shield
open Interval NearRim Band Hall
noncomputable section
variable {a c i j t b l m r x y z : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem hallPair (s : Size a c) (hh : HallLaw a c) (u : Shield a c j l P)
    (w : T a P a%2=0) (v : 0<i) (h : i<a) (p : P (2*a+i))
    (ok : i%2=0 ∨ l<i ∨ c-4≤i)
    (bd : ∀ z, duo a c P (2*a) (2*a+i) z → z<2*a+j) :
    Loss a c off (duo a c P (2*a) (2*a+i)) := by
  have := s.width;have := s.offset;have := s.even;have := u.start; have := u.stop
  have := u.le;have := u.pos;have := u.even
  let Q := duo a c P (2*a) (2*a+i)
  have f := duoFrame (x:=2*a) (y:=2*a+i) u.toFrame (by omega) (by omega)
  have row : ∀ y, y<a → (Q (a+y) ↔ y≠j) := by
    intro y h;unfold Q;rw [duoSame (by omega) (by omega) (by omega) (by omega),u.row y h]
  have absent : ¬Q (2*a) := fun r=>r.1.2 (.inl rfl)
  have eb : above a Q%2=0 := by
    unfold above; rw [popEq (Q:=P) (by intro z h r; exact duoSame (by omega) (by omega) (by omega) (by omega))]
    exact u.total s
  have ec : T a Q a%2=0 := by
    have eq := duoCount (a:=a) (x:=2*a) (l:=2*a) (r:=2*a+a) (u.before u.pos) p
      (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
    unfold T at w ⊢; unfold Q; rw [← eq] at w;omega
  by_cases lt : j<k a c
  · exact hh.near f (fun z h=>by have := bd _ h;omega)
      ((row 0 (by omega)).mpr (by omega)) absent eb ec
  refine hh.hall (m:=j-k a c) f (by unfold k;omega) (fun z h => by have := bd _ h;omega)
    (fun y l=> (row _ (by omega)).mpr (by omega)) absent eb ec ?_
  have sm : j-k a c≤c-4 := by unfold k;omega
  have old : ∀ x, 0<x → x<j-k a c → Q (2*a+x) → x≠l := by
    intro x a' b' q;exact ((u.short _ (by omega)).mp q.1.1).1
  refine ⟨fun x=>if x=i+1 then l-1 else x-1,?_⟩
  intro x a' b' q ex
  have := old _ a' b' q
  have d : (if x=i+1 then l-1 else x-1)<x ∧
      (if x=i+1 then l-1 else x-1)%2=1 ∧ (if x=i+1 then l-1 else x-1)≠i := by
    split <;> omega
  refine ⟨d.1,d.2.1,?_,?_⟩
  · dsimp only;rw [duoSame (by omega) (by omega) (by omega) (by omega)]
    exact (u.short _ (by omega)).mpr (by omega)
  intro y k m r o;have := old _ k m r;dsimp only
  split <;> split <;> omega

theorem zero (s : Size a c) (hh : HallLaw a c) (u : Shield a c j l P)
    (w : T a P a%2=0) : ¬Loss a c off (cut a c P (2*a)) := by
  have := s.width;have := s.offset;have := u.start;have := u.stop
  have p := (u.short (c-3) (by omega)).mpr (by rcases u.shape with h|⟨h,_⟩ <;> omega)
  refine done (survives p (by omega) (by omega))
    (u.hallPair s hh w (by omega) (by omega) p (by omega) ?_)
  intro z r;have := u.bound _ r.1.1;have := r.2;unfold D at this;omega

#print axioms hallPair
#print axioms zero
end
end NearPass.Guarded.Shield
