import DuoPassJRecur
namespace Screen.DuoPass.Y.Jump
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000

open Screen.Coast Cycle
variable {r z u v : Nat} {W : Board}

theorem offsetCount (P : Board) (b l r : Nat) :
    pop (fun z=>P (b+z)) l r=pop P (b+l) (b+r) := by
  induction r with
  | zero => rw [pop,pop0 (by intro z u v;omega)]
  | succ r ih =>
    rw [pop,←Nat.add_assoc,pop,ih]
    have : bit (fun z=>P (b+z)) r=bit P (b+r) := rfl
    rw [this];split <;> split <;> omega

theorem Position.blockOdd (s : Bounds a c k m) (g : Position a c k m j t P) :
    block a P%2=1 := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd
  have :=g.l;have :=g.u;have :=g.o;have :=g.e;have :=g.tl;have :=g.tu

  have v :=Narrow.sumPop (fun z=>P (3*a+z)) 2 (a+1)
  change pop (CrestPass.hole a P) 2 (a+1)+_=a+1-2 at v
  rw [offsetCount,show 3*a+(a+1)=4*a+1 by omega,Gap.add P (j:=3*a+3) (by omega) (by omega),
    popSingle (x:=3*a+2) (r:=3*a+3) (by omega) (by omega) g.q2 (by intro z l u _;omega)] at v
  have :=g.debt;unfold block;omega

theorem Position.pass (s : Bounds a c k m) (g : Position a c k m j t P)
    (l : 2≤x) (u : x≤a) (l' : 2≤y) (u' : y≤a)
    (px : P (3*a+x)) (py : cut a c P (3*a+x) (3*a+y)) (e : x=2 ∨ y=2)
    (o : pop (duo a c P (3*a+x) (3*a+y)) (4*a+k+3) (5*a)%2=1)
    (v : let R:=duo a c P (3*a+x) (3*a+y); Pairs a k m R ∨ ∃ i, Fork a k m i R) :
    Reply a c k m j x P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd
  have :=g.l;have :=g.u;have :=g.o;have :=g.e;have :=g.tl;have :=g.tu

  refine ⟨y,py,.inl (runOdd s (even s (Cycle.noY s)) ⟨kept s.toSize g.f (by omega) (by omega),
    ⟨⟨g.q0,by unfold D;omega⟩,by unfold D;omega⟩,
    ⟨⟨g.q1,by unfold D;omega⟩,by unfold D;omega⟩,
    ?_,?_,⟨⟨g.below _ (by omega) (by omega) (by omega),by unfold D;omega⟩,by unfold D;omega⟩,v,?_,o⟩)⟩
  · intro p;have h:=p.1.2;have :=p.2;unfold D at h this;omega
  · intro z p;have h:=p.1.2;have b:=p.2;have :=g.top _ p.1.1;unfold D at h b;omega
  have ne : x≠y := by intro h;subst x;exact py.2 (.inl rfl)
  let z:=max x y
  have top : z=x ∨ z=y := by unfold z;omega
  have q : P (3*a+z) := by rcases top with w|w <;> rw [w];exact px;exact py.1
  have p :=popDrop (Q:=duo a c P (3*a+x) (3*a+y)) (show 3*a+3≤3*a+z by unfold z;omega)
    (show 3*a+z<4*a+1 by omega) q (by
      intro v a b;rw [duo_eq];unfold Gone D;exact and_congr_right fun _=>by omega)
  have :=g.blockOdd s;unfold block at *;omega

theorem Position.two (s : Bounds a c k m) (g : Position a c k m j t P)
    (d : x=2 ∧ y=j+1 ∨ y=2 ∧ x=j+1)
    (o : pop (cut a c P (3*a+x)) (4*a+k+3) (5*a)%2=1)
    (safe : ∀ z, 4*a+k+3≤z → z<5*a → cut a c P (3*a+x) z → ¬D a c (3*a+y) z)
    (px : P (3*a+x)) : Reply a c k m j x P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l;have :=s.e;have :=s.odd
  have :=g.l;have :=g.u;have :=g.o;have :=g.e;have :=g.tl;have :=g.tu

  have py : cut a c P (3*a+x) (3*a+y) := by
    refine ⟨?_,by unfold D;omega⟩
    rcases d with h|h;rw [h.2];exact g.nextP;rw [h.1];exact g.q2
  let R:=duo a c P (3*a+x) (3*a+y)
  have q (z) (b : 3≤z) (u : z≤a) : R (3*a+z) ↔ P (3*a+z) ∧ z≠j+1 := by
    unfold R;rw [duo_eq];unfold Gone D;exact and_congr_right fun _=>by omega
  have low (z) (l : 3≤z) (u : z<m) (e : z%2=1)
      (p : z≠j → (P (3*a+z) ↔ P (3*a+z+1))) :
      R (3*a+z) ↔ R (3*a+z+1) := by
    rw [Nat.add_assoc (3*a),q _ (by omega) (by omega),q _ (by omega) (by omega),←Nat.add_assoc (3*a)]
    by_cases h : z=j
    · subst z;simp [g.miss]
    rw [p h];exact and_congr_right fun _=>by omega
  have high (z) (l : 4≤z) (u : z≤m)
      (p : P (3*a+k+z) ↔ P (3*a+k+z+1)) : R (3*a+k+z) ↔ R (3*a+k+z+1) := by
    rw [Nat.add_assoc (3*a) k,Nat.add_assoc (3*a),q _ (by omega) (by omega),q _ (by omega) (by omega),
      ←Nat.add_assoc (3*a) (k+z),←Nat.add_assoc (3*a),p]
    exact and_congr_right fun _=>by omega
  refine g.pass s (by omega) (by omega) (by omega) (by omega) px py (by omega) ?_ ?_
  · rw [popEq (Q:=cut a c P (3*a+x)) (by intro z l u;exact ⟨fun w=>w.1,fun w=>⟨w,safe _ l u w⟩⟩)]
    exact o
  rcases g.lay with h|⟨i,h⟩
  · exact .inl ⟨fun z l u e=>low z l u e (h.lo z l u e),fun z l u e=>high z l u (h.hi z l u e),
      fun z l u=>(q _ (by omega) (by omega)).mpr ⟨h.mid z l u,by omega⟩⟩
  have :=h.lower;have :=h.upper
  exact .inr ⟨i,by omega,h.upper,h.even,
    fun z l u=>(q _ (by omega) (by omega)).mpr ⟨h.band z l u,by omega⟩,
    fun w=>h.low w.1.1,fun w=>h.high w.1.1,
    fun z l u e b=>low z l u e (h.lo z l u e b),fun z l u e b=>high z l u (h.hi z l u e b)⟩
#print axioms Position.two

end
end Screen.DuoPass.Y.Jump

