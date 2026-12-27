import NearLineMiddleProtectedHall
namespace NearPass.Guarded.Shield
open Interval NearRim Band Hall
noncomputable section
variable {a c i j t b l m r x y z : Nat} {P Q : Board} {I : Mark}
set_option maxHeartbeats 1000000

theorem blockAB (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (pl : ProtectedLaw a c)
    (u : Shield a c j l P) (v : x<2*a) (p : P x) : ¬Loss a c off (cut a c P x) := by
  by_cases d : x<a
  · exact fun h=>u.free s ll hl _ d ⟨p,h⟩
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : a≤x)
  exact u.blockB s ll hl pl (by omega) p

theorem repair (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (u : Shield a c j l P) (v : l<c-4) (w : T a P a%2=0) :
    Loss a c off P := by
  have := s.width;have := s.offset;have := u.stop; have := u.pos
  have pl := protectedLaw s ll hl hh
  have bd := (u.shape.resolve_left (by omega)).2.2
  refine recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,b⟩
  by_cases d : x<2*a
  · exact u.blockAB s ll hl pl d p b
  obtain ⟨i,rfl⟩ := Nat.exists_eq_add_of_le (by omega : 2*a≤x)
  have := bd _ p
  by_cases z : i=0
  · subst i;exact u.zero s hh w b
  by_cases o : i<l ∧ i%2=1
  · exact u.cutOdd s pl o.1 o.2 b
  have ne : i≠l := by
    intro e;subst i;exact ((u.short l (by omega)).mp p).1 rfl
  have q := u.hallPair s hh w (by omega) (by omega) p (by omega) (fun _ r=>bd _ r.1.1)
  rw [swapped] at q
  exact done (survives (u.before u.pos) (by omega) (by omega)) q b

theorem blockC (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c) (hh : HallLaw a c)
    (u : Shield a c j (c-2) P) (w : T a P a%2=0) (v : i<c-2) :
    ¬Loss a c off (cut a c P (2*a+i)) := by
  have := s.width;have := s.offset;have := s.even;have := u.stop;have := u.start
  have p := u.before v
  by_cases zo : i=0
  · subst i;exact u.zero s hh w
  by_cases o : i%2=1
  · exact u.cutOdd s (protectedLaw s ll hl hh) v o
  by_cases near : j≤k a c+i
  · have b := u.hallPair s hh w (by omega) (by omega) p (by omega) (by
      intro z r; have := u.bound z r.1.1;have := r.2;unfold D at this;unfold k at near;omega)
    rw [swapped] at b
    exact done (survives (u.before u.pos) (by omega) (by omega)) b
  have := show i<c-4 by unfold k at near;omega
  have q := u.before (i:=c-4) (by omega)
  let Q := duo a c P (2*a+i) (2*a+(c-4))
  have bd : ∀ z, Q z → z<2*a+j := by
    intro z r; have := u.bound z r.1.1;have := r.2;unfold D at this;omega
  apply done (survives q (by omega) (by omega))
  refine repair s ll hl hh (P:=Q) (l:=i) (j:=j)
    ⟨duoFrame u.toFrame (by omega) (by omega),u.start,u.stop,?_,fun _ r=>.inl (bd _ r),
      by omega,by omega,.inr ⟨by omega,by omega,bd⟩,?_⟩ (by omega) ?_
  · intro y h;unfold Q;rw [duoSame (by omega) (by omega) (by omega) (by omega),u.row y h]
  · intro y h;unfold Q;rw [duoBefore (by omega) (by omega),u.short y h];omega
  have := duoCount (a:=a) (l:=2*a) (r:=2*a+a) p q
    (by omega) (by omega) (by omega) (by omega) (by omega) (by omega) c
  unfold T at w ⊢; unfold Q;omega

#print axioms repair
#print axioms blockC
end
end NearPass.Guarded.Shield
