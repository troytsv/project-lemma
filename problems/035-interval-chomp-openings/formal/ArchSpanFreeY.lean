import ArchSpanFree
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Span
open Current.Wide.Arch.Gate
set_option maxHeartbeats 1550000
variable {d L e z p : Nat}

theorem openY (s : Data a c k n) (f : Floor a c k P) (l : hi a+2<i) (r : i<lo a k+a)
    (t : seat a k i P) (b : ∀ j, P j → j<i+a) (w₀ : P (lo a k+a))
    (g : w a k P%2=high a k P%2) (q : w a k P%2=1 → i≤lo a k+k+1) :
    Loss a c off P := by
  have :=s.ranges
  have v : mid a k P+1=lo a k+a-(hi a+1):=cutCount (Nat.le_refl _) (Nat.le_refl _)
    (by omega : hi a+1≤i) r (fun j u d=>by rw [t _ (by omega) d];omega)
  have e : aligned a k P:=by
    intro j j₀;have :=j₀.low
    by_cases o:j=lo a k
    · omega
    exact False.elim (j₀.left _ (Nat.le_refl _) (by omega) w₀)
  apply Opened.loss s
  refine ⟨⟨f,fun j u d=>(t _ u (by omega)).mpr (by omega),by omega,
    fun j p=>by have :=b _ p;unfold endY;omega,
    .inr ⟨⟨hi a+1,by omega,by omega,(t _ (by omega) (by omega)).mpr (by omega)⟩,e⟩,
    fun _=>e⟩,g,?_⟩
  intro u j p;have :=q u;have :=b _ p;omega

theorem crossY (s : Data a c k n) (f : Complete a c k P) (l : hi a+2<i) (r : i<lo a k+a)
    (o : i%2=1) (u : lo a k+a<y) (g : y+n≤i+a) (d : i+a≤y+k+1)
    (q : y<hi a+a → i≤lo a k+k+1) : Answer a c P i y := by
  have :=s.ranges;obtain ⟨v,h⟩:=supply s f
  have b (j) (p:duo a c P i y j):j<i+a:=by
    have :=p.1.2;have :=p.2;unfold D at *;omega
  have line (j) (u:lo a k≤j) (r:j<lo a k+2*a) :
      duo a c P i y j ↔ j<i+a ∧ j≠i ∧ j≠y := by
    rw [duo_eq,and_iff_right (f.haveAt _ (by omega) (by omega))];unfold Gone D;omega
  refine f.pairOn (by omega) (by omega) (by omega) (by omega) (by unfold D;omega) ?_
  apply openY (i:=i) s (shared2 s h (by omega) (by omega)) l r _ b
    ((line _ (by omega) (by omega)).mpr (by omega))
  · by_cases j:y<hi a+a
    · have w₁:w a k (duo a c P i y)+1=hi a+a-(lo a k+a):=
        cutCount (Nat.le_refl _) (Nat.le_refl _) (by omega) j
          (fun x u d=>by rw [line x (by omega) (by omega)];omega)
      have h₁:high a k (duo a c P i y)=i+a-(hi a+a):=
        blockCount (Nat.le_refl _) (by unfold endY;omega)
          (fun x u d=>by unfold endY at d;rw [line x (by omega) (by omega)];omega)
      omega
    have w₁:w a k (duo a c P i y)=hi a+a-(lo a k+a):=
      popfull (fun x u d=>by rw [line x (by omega) (by omega)];omega)
    have h₁:high a k (duo a c P i y)+1=i+a-(hi a+a):=
      cutCount (Nat.le_refl _) (by unfold endY;omega) (by omega) (by omega : y<i+a)
        (fun x u d=>by unfold endY at d;rw [line x (by omega) (by omega)];omega)
    omega
  · intro w₁;apply q
    by_cases j:y<hi a+a
    · exact j
    have w₂:w a k (duo a c P i y)=hi a+a-(lo a k+a):=
      popfull (fun x u d=>by rw [line x (by omega) (by omega)];omega)
    omega
  intro j l r;rw [line j l (by omega)];omega
#print axioms crossY
end Span
end
end Current.Wide.Arch

