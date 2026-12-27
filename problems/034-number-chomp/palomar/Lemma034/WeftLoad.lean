module

public import Lemma034.WeftBounds

@[expose] public section

namespace Chomp.Repeat
open Numbers Series Fan Exchange Box Spikes Actual Fence Band Marks4 Sparse
variable {R U A B T E W G X Y : Pool} {J h n z x y i j k a b t p q r w m d : Nat}
variable {Q : Quad} {D : Nat → Quad} {F : Nat → Nat → Nat} {c : Nat → Int} {f : Nat → Nat}
variable {M : Nat → Nat → Int}
namespace Family
variable (u : Family R U A B J h n D F M)
include u

theorem alone (z : Nat) : num n (fun i => bandHit (D i) z)≤1 := by
  by_cases e : ∃ i, i<n ∧ bandHit (D i) z
  · obtain ⟨i,b,t⟩ := e
    apply Nat.le_of_eq
    apply single (U:=fun i => bandHit (D i) z) b t
    intro j a w
    unfold bandHit at t w
    rcases Nat.lt_trichotomy i j with q|q|q
    · have := u.spaced i j q a;omega
    · exact q.symm
    have := u.spaced j i q b
    omega
  have zero : num n (fun i => bandHit (D i) z)=0 :=
    Classical.byContradiction fun a => e (Fan.nonempty a)
  omega

theorem charged (z' : R z) (pos : 0<z) (sm : z<54*J) :
    num n (fun i => ¬reliable R A (54*J) h (D i) (F i) z)≤2 := by
  have a := u.plane.below _ z' sm
  have s : span3 J z := by
    rcases u.plane.classify a with t|t|t
    · omega
    · exact .inl t
    exact .inr (.inl t)
  have err (i : Nat) (e : i<n) (w : ¬reliable R A (54*J) h (D i) (F i) z) :
      toll F M z i ∨ bandHit (D i) z := by
    by_cases v : quietAt (F i) (M i) z
    · exact .inr (Classical.byContradiction fun b =>
        w ((u.atRow i e).few s b ((u.atRow i e).fixed a v) z'))
    exact .inl v
  rcases a with t|t|t
  · omega
  · exact Nat.le_trans (doubleBound (A:=toll F M z) (V:=fun i => bandHit (D i) z) err)
      (Nat.add_le_add (u.paid _ t) (u.alone z))
  apply Nat.le_trans _ (u.paid2 _ t)
  apply partialSize
  intro i e w
  apply (err _ e w).resolve_right
  have := (u.atRow _ e).dims
  have := u.plane.endRow
  have := u.plane.band _ t
  unfold bandHit
  omega

theorem joined (a : A x) (b : B y) :
    num n (fun i => ¬reliable R A (54*J) h (D i) (F i) (x+y))≤3 := by
  refine Nat.le_trans (doubleBound ?_) (Nat.add_le_add (u.paid x a) (u.paid2 y b))
  intro i e w
  have p := u.atRow _ e
  have := p.dims
  have := u.plane.endRow
  have := (u.plane.label _ a).2
  have := u.plane.band _ b
  by_cases z : quietAt (F i) (M i) x
  · exact .inr fun z' => w (p.few (.inr (.inr (by omega))) (by unfold bandHit;omega)
      (p.fixed2 a b z z') (u.plane.full _ (by omega)))
  exact .inl z

end Family

namespace Family
variable (u : Family R U A B J h n D F M)
include u

theorem restore (w : i<n) (j' : j<n) (e : witness A J z (D j) a b)
    (fa : quietAt (F i) (M i) a) (fb : quietAt (F i) (M i) b)
    (l : 54*J≤z) (r : ¬bandHit (D i) (z-54*J))
    (t : rim (D i) x) (v : p<(D i).w) (hit : link R z (54*J+x+p)) :
    link R z (54*J+F i x+p) := by
  have paint := u.atRow i w
  obtain ⟨y,c,d⟩ := paint.identify l r t v hit
  obtain ⟨s,g,k,k',eq⟩ := e
  have b' := (u.atRow _ j').first (point g)
  have w' := u.close i j w j' b x y a p k s (paint.first (point t)) c b' v k' (by omega)
  rw [fa.1,fb.1] at w'
  exact ⟨_,(u.plane.label _ (paint.label _ c)).1,by omega⟩

end Family

namespace Family
variable (u : Family R U A B J h n D F M)
include u

theorem strips (w : i<n) (j' : j<n) (e : witness A J z (D j) a b)
    (fa : quietAt (F i) (M i) a) (fb : quietAt (F i) (M i) b)
    (l : 54*J≤z) (r : ¬bandHit (D i) (z-54*J)) :
    stripe R J (D i) z := by
  intro p t
  have v := u.atRow _ w
  have x : F i (D i).a=(D i).b := v.turn 0 (.inl rfl)
  have y : F i (D i).b=(D i).a := v.switch (.inl rfl)
  constructor
  · intro h
    have g := u.restore w j' e fa fb l r (.inl rfl) t h
    rwa [x] at g
  intro h
  have g := u.restore w j' e fa fb l r (.inr rfl) t h
  rwa [y] at g

theorem most (l : elsewhere A B J z) :
    num n (fun i => ¬Fits R (54*J) h (D i) (F i) z)≤3 := by
  let V := fun i => bandHit (D i) (z-54*J)
  have hue : num n V≤1 := u.alone _
  by_cases w : ∃ j, j<n ∧ ∃ a b, witness A J z (D j) a b
  · obtain ⟨j,j',a,b,e⟩ := w
    have q : num n (fun i => toll F M a i ∨ toll F M b i)≤2 :=
      Nat.le_trans (doubleBound (A:=toll F M a) (V:=toll F M b) (fun _ _ y => y))
        (Nat.add_le_add (u.paid _ ((u.atRow _ j').first (point e.2.1))) (u.paid _ e.1))
    refine Nat.le_trans (doubleBound ?_) (Nat.add_le_add hue q)
    intro i i' k
    by_cases v : V i
    · exact .inl v
    right
    by_cases f : quietAt (F i) (M i) a
    · exact .inr fun t => k ((u.atRow _ i').large l v (u.strips i' j' e f t l.1 v))
    exact .inl f
  refine Nat.le_trans (partialSize (A:=V) ?_) (by omega)
  intro i i' k
  have p := u.atRow _ i'
  exact Classical.byContradiction fun v =>
    k (p.large l v (p.none l.1 v fun a b r => w ⟨i,i',a,b,r⟩))

theorem budget (a : R z) (e : 0<z) :
    num n (fun i => ¬reliable R A (54*J) h (D i) (F i) z)≤3 := by
  by_cases b : z<54*J
  · exact Nat.le_trans (u.charged a e b) (by decide)
  by_cases k : crown A B z
  · obtain ⟨x,y,l,r,rfl⟩ := k
    exact u.joined l r
  exact Nat.le_trans (partialSize (fun i _ w t => w (stable t))) (u.most ⟨by omega,k⟩)

end Family
end Chomp.Repeat
