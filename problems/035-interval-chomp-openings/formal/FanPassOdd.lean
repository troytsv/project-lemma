import FanPassFrame
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}
variable {j : Nat}
theorem dropFar (s : Size a c) (g : Legal a c P) (t : P (a-1))
    (k : i<a-c) (r : split a c i P) (n : ground a c P%2=0)
    (u0 : P 0) (o : P 1) (d : P 2) (na : ¬P a)
    (no : ¬least a i P 2) (l : low a i P%2=0) : Win a c P := by
  have := s.width;have := s.offset
  by_cases f : far a c i P%2=0
  · exact takeT s g t k (fun _ p => (r _ p).imp_right Or.inl) n l f
  obtain ⟨y,a0,b,p⟩ := popPoint (P:=P) (l:=2*a+1-c+i) (r:=2*a-1)
    (by unfold far at f;omega)
  have w := (clearF s g p (by omega) b).1
  refine Play.pick w (three s (step g _) (survives t (by omega) (by omega)) k
    ?_ (survives u0 (by omega) (by omega)) (survives o (by omega) (by omega))
    (survives d (by omega) (by omega)) (fun f => na f.1)
    (by have := grDrop (a:=a) (c:=c) w (by omega);omega)
    (by unfold low;rw [cPop (by omega) (by omega)];exact l) ?_)
  · intro z q;have := r _ q.1;have := q.2;unfold D at this;omega
  rintro ⟨q,p,b⟩
  exact no ⟨q,p.1,fun z k p => b _ k (survives p (by omega) (by omega))⟩

theorem oddToT (s : Size a c) (g : Legal a c P) (t : P (a-1)) (k : i<a-c)
    (r : rows a c i P) (l : low a i P%2=1) (f : far a c i P%2=1)
    (b : least a i P u) (d : last a c i P v) (o : (ground a c P+u+v+1)%2=0) :
    Win a c P := by
  have := s.width;have := s.offset
  apply Play.pick t
  apply (bare s (step g _) (gone _ _ _ _) k (rowsT s k r)).mpr
  exact .inr ⟨(by unfold low;rw [cPop (by omega) (by omega)];exact l),
    (by unfold far;rw [cPop (by omega) (by omega)];exact f),u,v,
    ⟨b.1,survives b.2.1 (by omega) (by have := b.1;omega),fun w r p => b.2.2 w r p.1⟩,
    ⟨d.1,d.2.1,survives d.2.2.1 (by omega) (by have := d.2.1;omega),
      fun _ k h p => d.2.2.2 _ k h p.1⟩,by rwa [grSame (by omega)]⟩

theorem oddToWings (s : Size a c) (g : Legal a c P) (t : P (a-1)) (k : i<a-c)
    (r : split a c i P) (n : ground a c P%2=0) (z : P 0) (o : P 1) (d : P 2)
    (na : ¬P a) (f : far a c i P%2=0) (b : least a i P u) (e : u%2=1 ∨ 3≤u) :
    Win a c P := by
  have := s.width;have := s.offset
  have bu := b.1
  have pu := forceA s g b.2.1 (x:=u) (by omega) (by unfold D;omega)
  have rem (y) (p : cut a c P u y) :
      y<a ∨ 2*a+1-c+i≤y ∧ y<2*a-1 := by
    have := r _ p.1;have := p.2;unfold D at this
    by_cases l : y<a
    · exact .inl l
    by_cases m : y<a+u
    · exact False.elim (b.2.2 (y-a) (by omega) (by rw [Nat.add_sub_of_le (by omega)];exact p.1))
    omega
  by_cases o1 : u=1
  · subst u
    have q := survives (a:=a) (c:=c) (x:=2) b.2.1 (by omega) (by omega)
    refine Play.pick d (wings s (step g _) (i:=2)
      ⟨survives t (by omega) (by omega),survives z (by omega) (by omega),
       .inr (.inr ⟨rfl,survives o (by omega) (by omega),gone _ _ _ _,q,
       by have := grDrop (a:=a) (c:=c) d (by omega);omega⟩)⟩ ?_ ?_)
    · intro y p;have := r _ p.1;have := p.2;unfold D at this
      have ne : y≠a := fun v => na (v ▸ p.1)
      unfold rim;omega
    unfold far
    rw [popEq (Q:=P) (by
      intro y l m;exact ⟨fun q => q.1,fun q => ⟨q,by unfold D;omega⟩⟩)]
    by_cases small : i≤c-2
    · rw [popAdd _ (j:=2*a+1-c+i) (by omega) (by omega),
        pop0 (r:=2*a+1-c+i) (by intro y l m q;have := r _ q;omega),Nat.zero_add]
      exact f
    rw [pop0 (by intro y l m q;have := r _ q;omega)]
  refine Play.pick pu (wings s (step g _) (i:=0)
    ⟨survives t (by omega) (by omega),survives z (by omega) (by omega),
      .inl ⟨rfl,iff_of_true (survives o (by omega) (by omega))
        (survives d (by omega) (by omega)),by have := grDrop (a:=a) (c:=c) pu (by omega);omega⟩⟩
    (fun _ p => by have := rem _ p;unfold rim;omega) ?_)
  unfold far
  by_cases small : i≤c-2
  · rw [popAdd _ (j:=2*a+1-c+i) (by omega) (by omega),
      pop0 (r:=2*a+1-c+i) (by intro y l m q;have := rem _ q;omega),Nat.zero_add]
    rw [popEq (Q:=P) (by
      intro y l m;exact ⟨fun q => q.1,fun q => ⟨q,by unfold D;omega⟩⟩)]
    exact f
  rw [pop0 (by intro y l m q;have := rem _ q;omega)]
end
end Rim.Fans
