import GroundPin
namespace Rim
open Interval
noncomputable section
variable {a c x : Nat} {P : Board}

theorem answerO (s : Size a c) (d : Deck a c P) (ne : O a c P ≠ 0)
    (e : Line (N c P) (O a c P-1) (edge a P) (Z a c P) (toe a P)) :
    Return a c (Ground a c) P := by
  obtain ⟨x,l,r,p⟩ := popPoint ne
  obtain ⟨b,n,o,h,z,t⟩ := cutO s d ⟨l,r⟩ p
  refine .inr ⟨_,p,.inl ⟨b,?_⟩⟩
  unfold table
  rw [n,show O a c (cut a c P x) = O a c P-1 by omega,h,z,t]
  exact e

theorem answerE (s : Size a c) (d : Deck a c P) (v : edge a P=1)
    (e : Line (N c P) (O a c P) 0 (Z a c P) (toe a P)) :
    Return a c (Ground a c) P := by
  obtain ⟨x,m,p⟩ := edgePoint v
  obtain ⟨b,n,o,h,z,t⟩ := cutE s d m p
  refine .inr ⟨_,p,.inl ⟨b,?_⟩⟩
  unfold table
  rw [n,o,show edge a (cut a c P x)=0 by omega,z,t]
  exact e

theorem answerToe (s : Size a c) (d : Deck a c P) (v : toe a P=1)
    (w : Z a c P%2=1) (n : N c P%2=0) (o : O a c P%2=0) (g : edge a P=0) :
    Return a c (Ground a c) P := by
  have := s.offset
  have p := onToe v
  obtain ⟨b,k,f,h,z,t⟩ := cutZ s d ⟨by omega,by omega⟩ p
  refine .inr ⟨_,p,.inl ⟨b,?_⟩⟩
  unfold table
  rw [k,f,h,t,ite_eq_left rfl]
  exact .one n o g (by omega) rfl

theorem toeOther (s : Size a c) (t : toe a P=1) (k : Z a c P≠1) :
    ∃ x, a+3≤x ∧ x<a+c+1 ∧ P x := by
  have := s.offset
  apply Classical.byContradiction
  intro no
  apply k
  apply popSingle (by omega) (by omega) (onToe t)
  intro z l r p
  apply Classical.byContradiction; intro e
  exact no ⟨z,by omega,r,p⟩

theorem answerZ (s : Size a c) (d : Deck a c P)
    (e : Line (N c P) (O a c P) (edge a P) (Z a c P-1) (toe a P))
    (ne : Z a c P≠0) (t : toe a P=1 → Z a c P≠1) :
    Return a c (Ground a c) P := by
  have h : ∃ x, a+3≤x ∧ x<a+c+1 ∧ P x := by
    by_cases v : toe a P=1
    · exact toeOther s v (t v)
    obtain ⟨x,l,r,p⟩ := popPoint ne
    have k : x≠a+2 := by intro eq; subst x; exact v (bit1 p)
    exact ⟨x,by omega,r,p⟩
  obtain ⟨x,l,r,p⟩ := h
  obtain ⟨b,k,f,g,z,m⟩ := cutZ s d ⟨by omega,r⟩ p
  refine .inr ⟨_,p,.inl ⟨b,?_⟩⟩
  unfold table
  rw [k,f,g,show Z a c (cut a c P x)=Z a c P-1 by omega,m,ite_eq_right (show a+2≠x by omega)]
  exact e

theorem groundO (s : Size a c) (u : Ground a c P) (h : low a c x) (p : P x) :
    Return a c (Ground a c) (cut a c P x) := by
  obtain ⟨b,k,f,g,z,m⟩ := cutO s u.toDeck h p
  have v := u.line
  unfold table at v
  cases v with
  | one => apply answerO s b (by omega); apply Line.one <;> omega
  | two => apply answerO s b (by omega); apply Line.two <;> omega
  | three => apply answerO s b (by omega); apply Line.three <;> omega
  | four => apply answerE s b (by omega); apply Line.two <;> omega

theorem groundE (s : Size a c) (u : Ground a c P) (h : rim a x) (p : P x) :
    Return a c (Ground a c) (cut a c P x) := by
  obtain ⟨b,k,f,g,z,m⟩ := cutE s u.toDeck h p
  have v := u.line
  unfold table at v
  cases v with
  | one | two => omega
  | three => apply answerToe s b <;> omega
  | four => apply answerO s b (by omega); apply Line.two <;> omega

theorem groundZ (s : Size a c) (u : Ground a c P) (h : zed a c x) (p : P x) :
    Return a c (Ground a c) (cut a c P x) := by
  obtain ⟨b,k,f,g,z,m⟩ := cutZ s u.toDeck h p
  have v := u.line
  have r := b.toFloor.sum
  unfold table at v
  cases v with
  | two | four => left; right; omega
  | one =>
    have e : toe a (cut a c P x)=0 := by rw [m]; split <;> omega
    apply answerZ s b _ (by omega) (by omega)
    apply Line.one <;> omega
  | three =>
    by_cases j : a+2=x
    · rw [ite_eq_left j] at m
      apply answerE s b (by omega); apply Line.one <;> omega
    rw [ite_eq_right j] at m
    have e : Z a c (cut a c P x)≠0 := by
      intro w
      have := s.offset
      exact popVoid (y:=a+2) w (by omega) (by omega) (onToe (by omega))
    apply answerZ s b _ e (by omega)
    apply Line.three <;> omega

end
end Rim
