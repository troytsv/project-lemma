import ArchGatePair
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Gate
open Profile CapeRead Relay
set_option maxHeartbeats 1800000
variable {d L e z p : Nat}
theorem Face.late (s : Size a c k n) (o : n%2=1)
    (h : Face a c k n d L p g r P) (t : P x) (l : 3*a+2≤x) (u : x+1<4*a)
    (e : ∀ y, 4*a+k≤y → y+1<5*a → P y → D a c x y) :
    Answer a c P x (3*a-1) := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big
  let Q:=duo a c P x (3*a-1)
  have m (i) (v : 2*a≤i) (w : i<3*a+n) (j : i≠x) (z : i≠3*a-1) : Q i:=
    ⟨⟨h.haveAt _ v w,by unfold D;omega⟩,by unfold D;omega⟩
  have b:∀ i, Q i → i+1<4*a:=by
    intro i q
    have f:=q.2;unfold D at f
    exact Nat.lt_of_not_ge fun g=>q.1.2 (e i (by omega) (by omega) q.1.1)
  have z:∃ i, 3*a+(n-2)≤i ∧ i≤3*a+k ∧ Q i:=by
    by_cases v:x=3*a+(n-2)
    · exact ⟨3*a+(n-1),by omega,by omega,m _ (by omega) (by omega) (by omega) (by omega)⟩
    exact ⟨3*a+(n-2),by omega,by omega,m _ (by omega) (by omega) (by omega) (by omega)⟩
  have q:Bank.Pier a c k n Q:=by
    refine ⟨(h.toReady.keep s (by omega)).keep s (by omega),b,
      fun i v w=>m _ v (by omega) (by omega) (by omega),fun p=>p.2 (.inl rfl),
      m _ (by omega) (by omega) (by omega) (by omega),
      m _ (by omega) (by omega) (by omega) (by omega),?_⟩
    obtain ⟨i,v,w,y⟩:=z
    exact Nat.pos_of_ne_zero fun k=>Rim.popVoid k v (by omega) y
  have j:=popDrop (Q:=Q) (by omega : 3*a≤x) (by omega : x<4*a-1) t (by
    intro i v w;unfold Q duo cut D;rw [and_iff_left (by omega)];apply and_congr_right;intro;omega)
  have f:=h.level s o
  refine ⟨t,⟨h.haveAt _ (by omega) (by omega),by unfold D;omega⟩,q.loss s (acceptsAll s o) ?_⟩
  change pop Q (3*a) (4*a)%2=_
  rw [Rim.popAdd Q (by omega : 3*a≤4*a-1) (by omega : 4*a-1≤4*a),
    pop0 (l:=4*a-1) (r:=4*a) (fun i v _ p=>by have :=b _ p;omega)]
  omega

theorem Face.beam (s : Size a c k n) (o : n%2=1) (h : Face a c k n d L p g r P)
    (t : P x) (l : 3*a+3≤x) (u : x+1<4*a) (a₀ : ¬P (4*a-1))
    (e : ∀ y, 4*a+k+1<y → y<5*a+1 → P y → D a c x y) :
    Answer a c P x (3*a+1) := by
  have :=s.sum;have :=s.offset;have :=s.wide;have :=s.big
  let Q:=duo a c P x (3*a+1)
  have m (i) (v : 2*a≤i) (w : i≤3*a+2) (j : i≠3*a+1) : Q i:=
    ⟨⟨h.haveAt _ v (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  have y:cut a c P x (3*a+1):=⟨h.haveAt _ (by omega) (by omega),by unfold D;omega⟩
  have b:∀ i, Q i → i+1<4*a:=by
    intro i q
    have f:=q.2;unfold D at f
    have g:i≠4*a-1:=fun z=>a₀ (z ▸ q.1.1)
    have w:i≠4*a:=fun z=>Nat.lt_irrefl _ ((h.layer _ (by omega) (by omega)).mp
      (show P (4*a) from z ▸ q.1.1)).1
    exact Nat.lt_of_not_ge fun g=>q.1.2 (e i (by omega) (by omega) q.1.1)
  have q:Beam.Deck a c k n Q:=
    ⟨⟨(h.toReady.keep s (by omega)).keep s (by omega),fun i l r=>m _ l (by omega)
      (by omega)⟩,b,m _ (by omega) (by omega) (by omega),2,by omega,by omega,rfl,
      m _ (by omega) (by omega) (by omega),fun i l r v=>v.2 (.inl (by omega))⟩
  have j:=popDrop (Q:=cut a c P x) (by omega : 3*a≤x) (by omega : x<4*a-1) t (by
    intro i v w;unfold cut D;apply and_congr_right;intro;omega)
  have z:=popDrop (Q:=Q) (by omega : 3*a≤3*a+1) (by omega : 3*a+1<4*a-1) y (by
    intro i v w;unfold Q duo;apply and_congr_right;intro;unfold D;omega)
  have f:=h.level s o
  refine ⟨t,y,q.loss s (acceptsAll s o) ?_⟩
  change pop Q (3*a) (4*a)%2=_
  rw [Rim.popAdd Q (by omega : 3*a≤4*a-1) (by omega : 4*a-1≤4*a),
    pop0 (l:=4*a-1) (r:=4*a) (fun i v _ p=>by have :=b _ p;omega)]
  omega
#print axioms Face.late
#print axioms Face.beam
end Gate
end
end Current.Wide.Arch

