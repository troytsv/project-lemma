import CoastPassBowEdge
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000
namespace Bay
open Narrow Shore Screen.DuoPass
open Wing
variable {M:Prop}
variable (s:Bounds a c k n) (h:Bow a c k n j M P)
include s h

theorem Bow.early (l:4*a+2≤x) (u:x<4*a+(n-1)) : Move a c k P x := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have :=h.idx
  obtain ⟨i,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a≤x)
  by_cases e:i%2=0
  · by_cases b:j=n
    · exact (h.matchPair s (i:=i) (r:=n+1) (by omega) (by omega) (by omega)).1
    exact (h.matchPair s (i:=i) (r:=k+2) (by omega) (by omega) (by omega)).1
  by_cases d:j=n-1
  · exact h.reach s (by omega) (by omega) (by omega) d
  exact (h.matchPair s (i:=i) (r:=k+i) (by omega) (by omega) (by omega)).1

theorem Bow.later (l:4*a+k+3≤x) (u:x<4*a+k+(n-1)) : Move a c k P x :=by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have :=h.idx
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (by omega:4*a+k≤x)
  rw [Nat.add_assoc]
  by_cases d:j=n-1
  · exact (h.matchPair s (i:=n-2) (r:=k+t) (by omega) (by omega) (by omega)).2
  by_cases e:t%2=1
  · exact (h.matchPair s (i:=t) (r:=k+t) (by omega) (by omega) (by omega)).2
  exact (h.matchPair s (i:=t-1) (r:=k+t) (by omega) (by omega) (by omega)).2

theorem Bow.turns (W:Board) (v:inside (5*a+(k+2)) y W) (u:y≤6*a-1) (p:P x)
    (hi:x≠5*a+(n-1)) (other:4*a+k+(n-1)≤x → x<5*a → M) :
    ¬Loss a c off (cut a c (augment P W) x) := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e;have :=s.odd
  have :=h.idx
  by_cases l:x<4*a-n
  · by_cases d:x≤3*a+n
    · have eq : cut a c (augment P W) x=cut a c P x := by
        funext z;apply propext
        refine ⟨?_,fun y=>⟨.inl y.1,y.2⟩⟩
        rintro ⟨p|p,f⟩
        · exact ⟨p,f⟩
        have :=v _ p;unfold D at f;omega
      rw [eq]
      exact fun b=>before s h.f (fun _ l u=>h.first s l u) _ l ⟨p,b⟩
    have z:=CoastPass.center s.toSize s.e h.f (by omega) (j:=x-3*a) (by omega) (by omega)
    rw [show 3*a+(x-3*a)=x by omega] at z
    exact clearing v (by intro i a b;unfold D;omega) z.2.1 z.2.2
  have go : Move a c k P x := by
    by_cases b:x≤4*a
    · exact h.lower s (by omega) b
    by_cases d:x=4*a+1
    · subst x;exact h.start s
    by_cases e:x<4*a+(n-1)
    · exact h.early s (by omega) e
    by_cases w:x≤4*a+k+2
    · exact h.middle s (by omega) w
    by_cases m:x<4*a+k+(n-1)
    · exact h.later s (by omega) m
    by_cases k:x<5*a
    · exact h.edge s (by omega) k p (other (by omega) k)
    exact h.B s (by omega) p hi
  obtain ⟨z,a',b'⟩:=go
  exact clearing v (fun _ l u=>b' _ l (by omega)) a'.2.1 a'.2.2

#print axioms Bow.turns
end Bay
end
end Screen.Coast
