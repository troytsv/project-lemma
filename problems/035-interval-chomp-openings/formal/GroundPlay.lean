import GroundHigh

namespace Rim
open Interval
noncomputable section
variable {a c x : Nat} {P : Board}

theorem answerMin (s : Size a c) (d : Deck a c P) (t : toe a P=0) (z : Z a c P%2=1)
    (n : N c P%2=1) (o : O a c P%2=0) (h : edge a P=0) :
    Return a c (Ground a c) P := by
  have := s.width; have := s.offset
  obtain ⟨y,l,r,p,miny⟩ := popMin (show Z a c P ≠ 0 by omega)
  have ne : y≠a+2 := by intro e; subst y; unfold toe at t; rw [bit1 p] at t; omega
  have px := d.link y ⟨l,r⟩ p (y-a) (by omega) (by omega)
  obtain ⟨b,k,f,g,m⟩ := cutA s d (by omega) (by omega) px
  have w : Z a c (cut a c P (y-a))=0 := by
    apply pop0
    intro u v j q
    have e := q.2; unfold D at e
    exact miny _ v (by omega) q.1
  exact .inr ⟨_,px,.inl ⟨b,.one (by omega) (by omega) (by omega) (by omega) (by omega)⟩⟩

theorem answerFirst (s : Size a c) (d : Deck a c P) (t : toe a P=1) (z : Z a c P≠1)
    (n : N c P%2=0) (e : O a c P%2=edge a P) :
    Return a c (Ground a c) P := by
  have := s.width; have := s.offset
  obtain ⟨y,l,r,p⟩ := toeOther s t z
  have px := d.link y ⟨by omega,r⟩ p 3 (by omega) (by omega)
  obtain ⟨b,k,f,g,m⟩ := cutA s d (by omega) (by omega) px
  have v := survives (a:=a) (c:=c) (x:=3) (onToe t) (by omega) (by omega)
  have w : Z a c (cut a c P 3)=1 := by
    apply popSingle (by omega) (by omega) v
    intro u i j q
    have h := q.2; unfold D at h
    omega
  refine .inr ⟨_,px,.inl ⟨b,?_⟩⟩
  by_cases h : edge a P=0
  · apply Line.two <;> omega
  apply Line.four <;> omega

theorem groundA (s : Size a c) (u : Ground a c P) (l : 3≤x) (r : x<c+1) (p : P x) :
    Return a c (Ground a c) (cut a c P x) := by
  obtain ⟨b,k,f,g,m⟩ := cutA s u.toDeck l r p
  have v := u.line
  have w := b.toFloor.sum
  unfold table at v
  cases v with
  | one =>
    by_cases e : Z a c (cut a c P x)%2=0
    · left; right; omega
    apply answerMin s b <;> omega
  | two =>
    by_cases e : Z a c (cut a c P x)%2=0
    · apply answerFirst s b <;> omega
    apply answerToe s b <;> omega
  | three =>
    by_cases e : Z a c (cut a c P x)%2=0
    · left; right; omega
    apply answerE s b (by omega)
    apply Line.two <;> omega
  | four =>
    by_cases e : Z a c (cut a c P x)=1
    · apply answerO s b (by omega)
      apply Line.three <;> omega
    apply answerFirst s b <;> omega

theorem ground (s : Size a c) (u : Ground a c P) : Good a c P := by
  have := s.width; have := s.offset
  apply strategy _ _ (u.toDeck.sz s) u
  intro Q v
  refine ⟨groundSafe s v,?_⟩
  intro x p
  by_cases e : pin a x
  · exact groundPin s v e p
  unfold pin at e
  rcases v.rangeOK x p with h|⟨l,r⟩
  · by_cases j : x<c+1
    · exact groundA s v (by omega) j p
    exact groundO s v ⟨by omega,h⟩ p
  by_cases j : x<a+2
  · exact groundE s v ⟨by omega,j⟩ p
  exact groundZ s v ⟨by omega,r⟩ p

#print axioms ground
end
end Rim
