import FanPassBare
namespace Rim.Fans
open Interval
noncomputable section
variable {a c i x y z u v : Nat} {P Q : Board}
theorem rule {I : Mark} (g : Legal a c P) (b : ∀ z, P z → z<3*a) (h : I P)
    (f : ∀ Q, Legal a c Q → I Q →
      (∀ x, Q x → ∀ y, cut a c Q x y → I (duo a c Q x y) → Lose a c (duo a c Q x y)) →
      ¬fan a Q ∧ ∀ x, Q x → Win a c (cut a c Q x)) : Lose a c P := by
  induction d : count P (3*a) using Nat.strongRecOn generalizing P with
  | ind k ih =>
    apply Play.all
    all_goals
      have r := f P g h (by
        intro x px y py z
        have d1 := dropSize a c px _ (b x px)
        have d2 := dropSize a c py _ (b y py.1)
        exact ih _ (d ▸ Nat.lt_trans d2 d1)
          (Front.cutAt (Front.cutAt g (Nat.zero_le _)) (Nat.zero_le _))
          (fun _ p => b _ p.1.1) z rfl)
    · exact r.1
    · exact r.2

theorem step (g : Legal a c P) (x : Nat) : Legal a c (cut a c P x) :=
  Front.cutAt g (Nat.zero_le _)

theorem pair (g : Legal a c P) (x y : Nat) : Legal a c (duo a c P x y) :=
  step (step g x) y

theorem gone (a c x : Nat) (P : Board) : ¬cut a c P x x := fun h => h.2 (.inl rfl)

theorem grDrop (p : P x) (k : x<a-c) : ground a c (cut a c P x)+1=ground a c P :=
  dPop (by omega) (by omega) k p

theorem grSame (k : a-c≤x) : ground a c (cut a c P x)=ground a c P :=
  cPop (by omega) (by omega)

theorem grTwo (p : P x) (k : x<a-c) (q : cut a c P x y) (l : y<a-c) :
    ground a c (duo a c P x y)+2=ground a c P := by
  have := grDrop p k; have := grDrop q l; unfold duo;omega

theorem grMiss (s : Size a c) (k : i<a-c) (m : miss a c i P) : ground a c P%2=0 := by
  have := s.even;have := s.odd
  have h := popDrop (P:=allPts) (Q:=P) (Nat.zero_le _) k True.intro (by
    intro z _ u; simp only [m _ u,allPts,true_and])
  rw [popfull (P:=allPts) (fun _ _ _ => True.intro)] at h
  unfold ground;omega

theorem forceA (_s : Size a c) (g : Legal a c P) (p : P y) (u : x<a-c)
    (d : D a c x y) : P x := g.2.2 _ p _ (.inl u) d

theorem safeB (s : Size a c) (g : Legal a c P) (p : P a) : ¬fan a P := by
  have := s.width; have := s.offset
  have z : P 0 := forceA s g p (by omega) (by unfold D;omega)
  exact fun f => f.2.elim (fun n => n z) (fun h => h.2.1 p)

theorem bareEven (s : Size a c) (g : Legal a c P) (n : ¬P (a-1)) (b : i<a-c)
    (r : split a c i P) (e : ground a c P%2=0) (l : low a i P%2=0)
    (f : far a c i P%2=0) : Lose a c P := (bare s g n b r).mpr (.inl ⟨e,l,f⟩)

theorem flat (s : Size a c) (g : Legal a c P) (n : ¬P (a-1)) (b : i<a-c)
    (r : ∀ t, P t → t<a+i) (e : ground a c P%2=0) (l : low a i P%2=0) :
    Lose a c P := by
  have := s.width; have := s.offset
  exact bareEven s g n b (fun _ p => .inl (r _ p)) e l (by
    unfold far; rw [pop0 (by intro z u _ p;have := r _ p;omega)])

theorem rowsT (s : Size a c) (b : i<a-c) (r : rows a c i P) :
    split a c i (cut a c P (a-1)) := by
  have := s.width;have := s.offset
  rintro z ⟨p,q⟩
  have := r z p; unfold D at q;omega

theorem takeT (s : Size a c) (g : Legal a c P) (t : P (a-1)) (b : i<a-c)
    (r : rows a c i P) (e : ground a c P%2=0) (l : low a i P%2=0)
    (f : far a c i P%2=0) : Win a c P := by
  have := s.width;have := s.offset
  apply Play.pick t
  refine bareEven s (step g _) (gone _ _ _ _) b (rowsT s b r) ?_ ?_ ?_
  · rwa [grSame (by omega)]
  · unfold low;rw [cPop (by omega) (by omega)];exact l
  · unfold far;rw [cPop (by omega) (by omega)];exact f

theorem noT (s : Size a c) (g : Legal a c P) (b : i<a-c) (r : rows a c i P)
    (ne : ¬(ground a c P%2=0 ∧ low a i P%2=0 ∧ far a c i P%2=0))
    (no : ¬(low a i P%2=1 ∧ far a c i P%2=1)) : Win a c (cut a c P (a-1)) := by
  have := s.width;have := s.offset
  apply (total (cutBound ..)).resolve_right
  change ¬Lose _ _ _
  rw [show Lose a c (cut a c P (a-1)) ↔ _ from bare s (step g _) (gone _ _ _ _) b (rowsT s b r)]
  unfold disjoint
  rw [grSame (by omega)]
  unfold low far
  rw [cPop (by omega) (by omega),cPop (by omega) (by omega)]
  exact fun z => z.elim ne (fun j => no ⟨j.1,j.2.1⟩)

theorem vanish (s : Size a c) (r : small a i P) : far a c i P=0 := by
  have := s.width;have := s.offset
  apply pop0;intro t l u p;have := r _ p;omega

theorem byT (s : Size a c) (g : Legal a c P) (t : P (a-1)) (b : i<a-c)
    (r : small a i P) (e : ground a c P%2=0) (l : low a i P%2=0) :
    Win a c P :=
  takeT s g t b (fun _ p => (r _ p).imp_right Or.inr) e l (by rw [vanish s r])

#print axioms rule
#print axioms takeT
#print axioms noT
end
end Rim.Fans
