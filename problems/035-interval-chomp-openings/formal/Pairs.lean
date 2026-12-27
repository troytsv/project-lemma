import Rule

namespace Interval
open JournalSix

def On (R : Pair) (z : Nat) := ∃ x y, R x y ∧ (z=x ∨ z=y)
def Kept (P : Board) (R : Pair) := ∀ x y, R x y → (P x ↔ P y)
def Gone (a c x y z : Nat) := D a c x z ∨ D a c y z

def Sound (a c : Nat) (R : Pair) : Prop :=
  (∀ x y, R x y → 0<x ∧ x<y ∧ y<x+a) ∧
  (∀ x y i j, R x y → R i j → (Gone a c x y i ↔ Gone a c x y j))

variable {a c n x y : Nat} {P Q : Board} {R : Pair}

theorem duo_eq (a c : Nat) (P : Board) (x y z : Nat) :
    duo a c P x y z ↔ P z ∧ ¬Gone a c x y z := by
  unfold duo cut Gone
  exact ⟨fun h => ⟨h.1.1,fun t => t.elim h.1.2 h.2⟩,
    fun h => ⟨⟨h.1,fun d => h.2 (.inl d)⟩,fun d => h.2 (.inr d)⟩⟩

theorem swapped (a c : Nat) (P : Board) (x y : Nat) :
    duo a c P x y = duo a c P y x := by
  funext z; apply propext; rw [duo_eq,duo_eq]
  exact and_congr_right (fun _ => not_congr or_comm)

theorem balanced (r : Region a c) (tame : Sound a c R) (bound : ∀ i, P i → i<n)
    (zero : P 0) (W : Board) (cover : ∀ i, P i → i≠0 → W i ∨ On R i)
    (kept : Kept P R) (w0 : ∀ i, W i → P i)
    (free : ∀ x y, R x y → ∀ i, W i → ¬Gone a c x y i)
    (release : ∀ Q : Board, (∀ i, Q i → P i) → Q 0 → Kept Q R →
      (∀ i, W i → Q i) → ∀ u, W u → u≠0 →
      ∃ v, cut a c Q u v ∧ v≠0 ∧ Wins a c .B (duo a c Q u v)) :
    Wins a c .B P := by
  let I : Board → Prop := fun Q =>
    (∀ i, Q i → P i) ∧ Q 0 ∧ Kept Q R ∧ (∀ i, W i → Q i)
  refine defend r I ?_ n bound zero ⟨fun _ t => t,zero,kept,w0⟩
  rintro Q ⟨sub,hz,k,w⟩ u hu nu
  rcases cover u (sub u hu) nu with h|⟨x,y,h,e⟩
  · obtain ⟨v,b,d,f⟩ := release Q sub hz k w u h nu
    exact ⟨v,b,d,.inr f⟩
  obtain ⟨xp,xy,ya⟩ := tame.1 x y h
  have ok : I (duo a c Q x y) := by
    refine ⟨fun i z => sub i z.1.1,⟨⟨hz,by unfold D; omega⟩,by unfold D; omega⟩,
      ?_,fun i hi => (duo_eq ..).mpr ⟨w i hi,free x y h i hi⟩⟩
    intro i j p
    rw [duo_eq,duo_eq]
    exact and_congr (k i j p) (not_congr (tame.2 x y i j h p))
  rcases e with rfl | rfl
  · exact ⟨y,⟨(k _ _ h).mp hu, by unfold D; omega⟩,by omega,.inl ok⟩
  · exact ⟨x,⟨(k _ _ h).mpr hu, by unfold D; omega⟩,by omega,.inl ((swapped ..) ▸ ok)⟩

theorem paired (r : Region a c) (tame : Sound a c R) (bound : ∀ i, P i → i<n)
    (zero : P 0) (cover : ∀ i, P i → i≠0 → On R i)
    (kept : Kept P R) : Wins a c .B P :=
  balanced r tame bound zero (fun _ => False)
    (fun i h v => .inr (cover i h v)) kept (fun _ t => t.elim)
    (fun _ _ _ _ t => t.elim) (fun _ _ _ _ _ _ t => t.elim)

def Adj (l h x y : Nat) : Prop := l≤x ∧ y=x+1 ∧ y<h ∧ x%2=l%2

theorem block {l h z : Nat} (hz : l≤z ∧ z<h) (even : l%2=h%2) :
    On (Adj l h) z := by
  by_cases d : z%2 = l%2
  · exact ⟨z,z+1,by unfold Adj; omega,.inl rfl⟩
  · exact ⟨z-1,z,by unfold Adj; omega,.inr rfl⟩

theorem extend {T : Pair} (e : ∀ x y, R x y → T x y) (v : On R x) : On T x := by
  obtain ⟨i,j,h,d⟩ := v
  exact ⟨i,j,e i j h,d⟩

end Interval
