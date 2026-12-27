module

public import Proof.Design

@[expose] public section

namespace Thin.Fold.Design
variable {r m a i k : Int} (D : Design r m a)

def wings := either D.left.all D.right.all
def outer := either D.wings (mesh r m D.E)

theorem apartLR : Apart D.left.all D.right.all := by
  rintro q ⟨_,h⟩ ⟨_,g⟩
  have := D.sizes
  have b : q.2=0 ∨ q.2=2*r+1 := (D.left.near h).2
  have w : q.2=m ∨ q.2=m-2*r-1 := (D.right.near g).2
  omega

theorem wingKey {p q : Dot} (h : D.wings p q) :
    (q.2=0 ∨ q.2=2*r+1) ∧ D.left.all p q ∨
    (q.2=m ∨ q.2=m-2*r-1) ∧ D.right.all p q := by
  rcases h with h|h
  · exact .inl ⟨(D.left.near h).2,h⟩
  exact .inr ⟨(D.right.near h).2,h⟩

theorem apartNet : Apart D.wings (mesh r m D.E) := by
  rintro q ⟨_,h⟩ ⟨_,g⟩
  have := D.sizes
  have := D.wingKey h
  have := D.net.range g
  omega

theorem outerSpan : Span r m a D.outer :=
  (D.left.span.join D.right.span D.apartLR).join (D.net.span D.room (by have := D.lower;omega))
    D.apartNet

theorem muted {i x : Int} (lo : 0≤i) (hi : i≤r) (low : m≤x) :
    Tally (D.wings (i,x)) ((if x=2*r then D.L.e i else 0)+(if x=m then D.R.e i else 0)) := by
  apply D.apartLR.sum
  · split
    · next h => rw [h]; exact D.left.atStrip _ lo hi
    have := D.sizes
    exact D.left.separate (show x≠0 by omega) (by assumption)
  split
  · next h => rw [h]; exact D.right.atStrip _ lo hi
  exact D.right.separate (show x≠m-1 by omega) (by assumption)

theorem outside {p : Dot} (h : Gnd r m a p) (z : m≤p.2) : Tally (D.outer p) 2 := by
  rcases p with ⟨i,x⟩
  change m≤x at z
  have w : raiseCol m (i,x-m)=(i,x) := by simp [raiseCol]
  have l : tailCell r m a (i,x-m) :=
    (tail_mark D.room _).mpr (by rw [w];exact ⟨h,z⟩)
  have b := D.net.rate _ l
  rw [w] at b
  apply (D.apartNet.sum (D.muted h.1 h.2.1 z) b).eqv (fun _ => Iff.rfl)
  simp only [weight,tips]
  by_cases eq : x=2*r
  · rw [ite_eq_left eq,ite_eq_left (show x-m=2*r+1-m-1 by omega)]
    by_cases g : x=m
    · rw [ite_eq_left g,ite_eq_left (show x-m=0 by omega)]; omega
    rw [ite_eq_right g,ite_eq_right (show x-m≠0 by omega)];omega
  rw [ite_eq_right eq,ite_eq_right (show x-m≠2*r+1-m-1 by omega)]
  by_cases g : x=m
  · rw [ite_eq_left g,ite_eq_left (show x-m=0 by omega)];omega
  rw [ite_eq_right g,ite_eq_right (show x-m≠0 by omega)];omega

def side (k i : Int) : Int :=
  (if i=0 then D.L.spend k else 0) + (if i=m-1 then D.R.spend k else 0)

theorem outerDegree (k i : Int) (_l : 0≤i) (h : i<m) : Tally (D.outer (k,i)) (D.side k i) := by
  have n : Tally (mesh r m D.E (k,i)) 0 := .zero fun _ u =>
    False.elim (Int.not_lt_of_ge (D.net.range u).1 h)
  have w : Tally (D.wings (k,i)) (D.side k i) := by
    unfold side
    apply D.apartLR.sum
    · split
      · next g => rw [g]; exact D.left.atRail _
      exact D.left.separate (by assumption) (show i≠2*r by have := D.upper;omega)
    split
    · next g => rw [g]; exact D.right.atRail _
    exact D.right.separate (by assumption) (show i≠m by omega)
  exact (D.apartNet.sum w n).eqv (fun _ => Iff.rfl) (by omega)

theorem outerKey (q : Dot) (h : Use D.outer q) :
    (q.2=0 ∧ Use D.left.all q) ∨ (q.2=m ∧ Use D.right.all q) ∨
      q.2=2*r+1 ∨ (m-2*r-1≤q.2 ∧ q.2<0) := by
  have := D.sizes
  rcases use_either.mp h with ⟨p,u⟩|⟨p,u⟩
  · rcases D.wingKey u with ⟨e|e,t⟩|⟨e|e,t⟩
    · exact .inl ⟨e,p,t⟩
    · exact .inr (.inr (.inl e))
    · exact .inr (.inl ⟨e,p,t⟩)
    exact .inr (.inr (.inr (by omega)))
  have := D.net.range u
  exact .inr (.inr (.inr (by omega)))

theorem fill {P : Dot → Prop} (h : Holds D.outer P)
    (l : ∀ i, 0≤i → i≤r → P (i,0))
    (t : ∀ i, 0≤i → i≤r → P (i,m-1))
    (p : Dot) (b : Gnd r m a p) (z : m≤p.2) : P p := by
  have end' : ∀ u, tailCell r m a u → 0<weight r m D.L.e D.R.e u → P (raiseCol m u) := by
    rintro ⟨k,x⟩ u d
    simp only [tailCell,region] at u
    simp only [weight,tips] at d
    have a := D.L.data.value k (by omega) (by omega)
    have c := D.R.data.value k (by omega) (by omega)
    have e : (x+m=2*r ∧ 0<D.L.e k) ∨ (x+m=m ∧ 0<D.R.e k) := by
      split at d <;> split at d <;> omega
    unfold raiseCol
    rcases e with ⟨eq,b⟩|⟨eq,b⟩
    · rw [eq]
      exact D.left.side_mark h.first.first l (by omega) (by omega) b
    rw [eq]
    exact D.right.side_mark h.first.last t (by omega) (by omega) b
  have eq : raiseCol m (p.1,p.2-m) = p := by simp [raiseCol]
  rw [←eq]
  exact D.net.inside P h.last end' _ ((tail_mark D.room _).mpr (by rw [eq];exact ⟨b,z⟩))

end Thin.Fold.Design
