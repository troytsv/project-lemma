import CrestPassEdge
namespace Current.Wide.Arch.CrestPass
open Interval Watch Profile CrestRead
noncomputable section
variable {a c k n r m i j x y s b : Nat} {P : Pos}
set_option maxRecDepth 5000
set_option maxHeartbeats 1500000

structure Shape (a c k n i j : Nat) (P : Pos) : Prop where
  f : Room a c (3*a) P
  hi : i<n
  oi : i%2=1
  ij : i<j
  up : j≤k+n
  flag : j=k ∨ j=n-1 ∧ i<j ∨ i=n-1 ∧ k≤j
  q : ∀ t, t<a → (P (3*a+t) ↔ t≠i ∧ t≠j ∧ (t≠k+n ∨ P (3*a+(k+n))))
  bound : ∀ t, P (4*a+t) → t<i
  paired : ∀ t, t%2=1 → (P (4*a+t) ↔ P (4*a+(t+1)))
  same : j≠k+n → (P (4*a) ↔ P (3*a+(k+n)))
  lone : j=k+n → P (4*a)

theorem kept (sz : Size a c k n) (f : Room a c (3*a) P)
    (l : 3*a≤x) (u : 3*a≤y) : Room a c (3*a) (duo a c P x y) :=
  ⟨(f.toReady.keep sz (by omega)).keep sz (by omega),
    fun t d e=>⟨⟨f.haveAt t d e,by unfold D;omega⟩,by unfold D;omega⟩⟩

theorem countTwo (u : 2≤i) (v : i<b) (l : 2≤x) (w : x<b) (ne : i≠x)
    (h : ∀ z, 2≤z → z<b → (P z ↔ z=i ∨ z=x)) : pop P 2 b=2 := by
  have p := popDrop (P:=P) (Q:=fun z=>z=i) l w ((h _ l w).mpr (.inr rfl))
    (by intro z e g; rw [h z e g]; omega)
  rw [popSingle (P:=fun z=>z=i) u v rfl (fun _ _ _ a=>a)] at p
  exact p.symm

theorem countThree (u : 2≤i) (v : i<j) (w : j<b) (l : 2≤x) (r : x<b)
    (ni : x≠i) (nj : x≠j)
    (h : ∀ z, 2≤z → z<b → (P z ↔ z=i ∨ z=j ∨ z=x)) : pop P 2 b=3 := by
  have p := popDrop (P:=P) (Q:=fun z=>z=i ∨ z=j) l r ((h _ l r).mpr (.inr (.inr rfl)))
    (by intro z e g; rw [h z e g]; omega)
  rw [countTwo u (by omega) (by omega) w (by omega) (fun _ _ _=>Iff.rfl)] at p
  exact p.symm

theorem witness {l r : Nat} (u : l≤x) (v : x<r) (p : P x) : pop P l r ≠ 0 := by
  have e := popDrop (Q:=fun z=>P z ∧ z≠x) u v p (by intro; intros; exact Iff.rfl)
  omega

theorem maxTwo {l r : Nat} (h : ∀ z, l≤z → z<r → P z → z=i ∨ z=j) :
    pop P l r ≤ 2 := by
  by_cases e : pop P l r=0
  · omega
  obtain ⟨x,u,v,p⟩:=popPoint e
  have d:=popDrop (Q:=fun z=>P z ∧ z≠x) u v p (fun _ _ _=>Iff.rfl)
  by_cases f : pop (fun z=>P z ∧ z≠x) l r=0
  · omega
  obtain ⟨y,g,m,q⟩:=popPoint f
  have :=h x u v p; have :=h y g m q.1
  have one:=popSingle (P:=fun z=>P z ∧ z≠x) g m q
    (by intro z a b t;have :=h z a b t.1;omega)
  omega

theorem syncLanding (sz : Size a c k n) (ev : n%2=0) (w : n+3≤k)
    (f : Room a c (3*a) P) (q0 : P (3*a)) (q1 : ¬P (3*a+1)) (cap : ∀ y, P y → y≤4*a)
    (same : P (4*a) ↔ P (3*a+(k+n)))
    (hi : i<n) (ij : i<j) (up : j<k+n)
    (flag : j=k ∨ j=n-1 ∧ i<j ∨ i=n-1 ∧ k≤j)
    (h : ∀ z, 2≤z → z<k+n → (hole a P z ↔ z=i ∨ z=j ∨ z=x))
    (alt : (i=1 ∧ x=1) ∨ (3≤i ∧ 2≤x ∧ x<k+n ∧ x≠i ∧ x≠j)) :
    Loss a c off P := by
  have :=sz.big
  have j2 : 2≤j := by omega
  refine settled sz ev w f q0 q1 cap (by rw [Nat.add_assoc]; exact same) ?_ ?_ ?_
  · rcases alt with r|⟨g,l,u,ni,nj⟩
    · rw [popSingle j2 up ((h _ j2 up).mpr (.inr (.inl rfl)))
        (by intro z l u q;have :=(h _ l u).mp q;omega)]
      decide
    rw [countThree (by omega) ij up l u ni nj h]
    decide
  · apply maxTwo (i:=j) (j:=x)
    intro z l u p
    have :=(h z (by omega) (by omega)).mp p
    omega
  rcases flag with t|g|g
  · exact .inl (witness (x:=j) (by omega) (by omega)
      ((h j (by omega) up).mpr (.inr (.inl rfl))))
  all_goals exact .inr ((h _ (by omega) (by omega)).mpr (by omega))
#print axioms syncLanding
end
end Current.Wide.Arch.CrestPass
