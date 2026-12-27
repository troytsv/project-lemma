module

public import Lemma034.ExchangeShape

@[expose] public section

/- Layer analysis on positive positions. The poison may remain on the board. -/


namespace Chomp.Fan
open Numbers Series Exchange Box

variable {S U V : Pool} {m b x y z a d j f n k N : Nat}

theorem counted (u : ∀ i, i<N → (U i ↔ V i)) : num N U = num N V :=
  same fun i q => congrArg Box.one (propext (u i q))

theorem nonempty (u : num N U ≠ 0) : ∃ i, i<N ∧ U i := by
  apply Classical.byContradiction
  intro w
  apply u
  have c : num N U = num N (fun _ => False) :=
    counted fun i q => ⟨fun h => w ⟨i,q,h⟩,False.elim⟩
  rw [c]
  simp only [num,miss (id : ¬False),uniform,Nat.mul_zero]

theorem single (q : x<N) (h : U x)
    (only : ∀ i, i<N → U i → i=x) : num N U = 1 := by
  have m := @uniqueSum (i:=x) (n:=N) (f:=fun i => Box.one (U i)) q
  exact (m fun i p t => miss fun b => t (only i p b)).trans (hit h)

theorem take_one (q : x<N) (h : U x)
    (eq : ∀ i, i<N → (V i ↔ U i ∧ i≠x)) : num N U = num N V + 1 := by
  have w := single (U:=fun i => U i ∧ i=x) q ⟨h,rfl⟩ (fun _ _ r => r.2)
  have s := splitNum N U (fun i => i=x)
  have e := counted eq
  rw [w] at s
  rw [e]
  exact s.symm.trans (Nat.add_comm _ _)

theorem others (q : x<N) (h : U x) (p : num N U % 2=0) :
    ∃ y, U y ∧ y≠x := by
  apply Classical.byContradiction
  intro e
  have := single q h fun i _ r => Classical.byContradiction fun a => e ⟨i,r,a⟩
  omega

structure Down (S U : Pool) (N : Nat) : Prop where
  bd : ∀ {x}, U x → x<N
  sub : ∀ {x}, U x → S x
  pred : ∀ {x y}, S x → U y → above S x y → U x

theorem refl (g : Numerical S m) (x : Nat) : above S x x := ⟨0,g.zero,by omega⟩
theorem chain (g : Numerical S m) (h : above S x y) (t : above S y z) : above S x z := by
  obtain ⟨a,p,q⟩ := h
  obtain ⟨b,r,s⟩ := t
  exact ⟨_,g.add p r,by omega⟩

theorem positive (g : Numerical S m) (h : safe S x) (u : above S x y) :
    safe S y := by
  obtain ⟨z,p,rfl⟩ := u
  exact ⟨g.add h.1 p,by have := h.2;omega⟩

theorem Down.cut (q : Down S U N) (g : Numerical S m) (z : Nat) :
    Down S (remove S U z) N where
  bd h := q.bd h.1
  sub h := q.sub h.1
  pred a c v := ⟨q.pred a c.1 v,fun t => c.2 (chain g t v)⟩

theorem Down.size (q : Down S U N) (g : Numerical S m) (a : safe U x) :
    num N (remove S U x) < num N U :=
  strict_size (fun _ h => h.1) a.1 (fun h => h.2 (refl g _)) (q.bd a.1)

theorem Down.play (q : Down S U N) (g : Numerical S m) :
    Losing S U ↔ ¬∃ z, safe U z ∧ Losing S (remove S U z) :=
  decisive g (fun _ h => q.bd h)

theorem opening_board (g : Numerical S m) (tail : Tail S f) (x : Nat) :
    Down S (apery S x) (x+f+1) where
  bd := by
    intro y a
    apply Nat.lt_of_not_ge
    intro h
    exact a.2 ⟨_,tail (y-x) (by omega),by omega⟩
  sub a := a.1
  pred a c v := ⟨a,fun t => c.2 (chain g t v)⟩

theorem under (a : Atom S x) (h : safe S y) (p : above S y x) : x=y := by
  obtain ⟨z,t,w⟩ := p
  rcases a.2 _ _ h.1 t w with e|e
  · exact (h.2 e).elim
  omega

def low (S U : Pool) : Pool := fun i => Atom S i ∧ U i

theorem low_cut (g : Numerical S m) (h : safe S x) (U : Pool) (y : Nat) :
    low S (remove S U x) y ↔ low S U y ∧ y≠x := by
  constructor
  · rintro ⟨a,v,p⟩
    exact ⟨⟨a,v⟩,fun e => p (e.symm ▸ refl g x)⟩
  rintro ⟨⟨a,v⟩,e⟩
  exact ⟨a,v,fun c => e (under a h c)⟩

theorem Down.lost (q : Down S U N) (g : Numerical S m) (h : low S U x) :
    num N (low S U)=num N (low S (remove S U x))+1 :=
  take_one (q.bd h.2) h (fun i _ => low_cut g h.1.1 _ i)

theorem unchanged (g : Numerical S m) (h : safe S x) (e : ¬Atom S x) (U : Pool) :
    low S (remove S U x)=low S U := by
  funext i
  apply propext
  rw [low_cut g h]
  exact ⟨And.left,fun t => ⟨t,fun v => e (v ▸ t.1)⟩⟩

end Chomp.Fan
