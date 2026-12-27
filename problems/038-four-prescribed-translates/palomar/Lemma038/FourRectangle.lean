module

public import Lemma038.FourCounts
public import Lemma038.FourFork
public import Lemma038.FourCycle

@[expose] public section

/-! A four-cycle of partners forces one of the diagonal equations. -/
namespace AbelianFour
open AbelianTriple Finset
variable {G : Type*} [AddCommGroup G] {S T : Finset G} {i j k l x : G}

private lemma reverse_opposite (ap : Free S) (one : OneOut S T) (inj : NoFork S T)
    (h : Four T i j k l) (hx : x ∈ S)
    (ij : x+(i-j) ∈ S) (absent : x+(i-j)+(k-l) ∉ S) : x+(i-j)+(l-k) ∈ S := by
  apply opposite ap one inj h.rot.rot.rot.swap.rot ij _ absent
  rwa [show x+(i-j)+(j-i)=x by abel]

private lemma missing_pair (ap : Free S) (one : OneOut S T) (inj : NoFork S T)
    (h : Four T i j k l) (hx : x ∈ S)
    (ij : x+(i-j) ∈ S) (kl : x+(k-l) ∈ S) (gap : x+(i-j)+(k-l) ∉ S) :
    i+l = j+k := by
  have left := reverse_opposite ap one inj h hx ij gap
  have right := reverse_opposite ap one inj h.rot.rot hx kl (by rwa [add_right_comm])
  have back := (ap _ left x hx _ right (by abel)).1
  calc
    i+l = x+(i-j)+(l-k)-x+(j+k) := by abel
    _ = j+k := by rw [back]; abel

variable [DecidableEq G]

/-- Witness an actual translate and keep all four inequalities for the parity calculation. -/
def Rectangle (T : Finset G) : Prop :=
  ∃ t a b : G, T = square t a b ∧ Four T t (t+a) (t+b) (t+a+b)

private lemma from_diagonal (h : Four T i j k l) (eq : i+l = j+k) : Rectangle T := by
  have corner : i+(j-i)+(k-i)=l := by
    calc
      _ = j+k-i := by abel
      _ = l := by rw [← eq]; abel
  refine ⟨i,j-i,k-i,?_,?_⟩
  · unfold square
    rw [corner,show i+(j-i)=j by abel,show i+(k-i)=k by abel]
    ext z
    simp only [mem_insert,mem_singleton]
    refine ⟨h.cases z,?_⟩
    rintro (rfl|rfl|rfl|rfl)
    · exact h.ha
    · exact h.hb
    · exact h.hc
    · exact h.hd
  · rw [corner,show i+(j-i)=j by abel,show i+(k-i)=k by abel]
    exact h

theorem rectangle (ap : Free S) (ft : Free T) (ne : S.Nonempty) (n : T.card = 4)
    (eq : (sums S T).card = 2*S.card) : Rectangle T := by
  obtain ⟨u,hu⟩ := ne
  have one := one_out ap ft n eq
  have inj := no_fork ap ft n one
  obtain ⟨a,b,c,d,h,ab,bc,cd,da⟩ := cycle ap n one inj hu
  by_cases p : u+(a-b)+(c-d) ∈ S
  · by_cases q : u+(b-c)+(d-a) ∈ S
    · have back := (ap _ p u hu _ q (by abel)).1
      have diag : a+c = b+d := by
        calc
          _ = u+(a-b)+(c-d)-u+(b+d) := by abel
          _ = b+d := by rw [back]; abel
      exact from_diagonal h.rot.swap.rot.rot.rot diag
    · exact from_diagonal h.rot (missing_pair ap one inj h.rot hu bc da q)
  · exact from_diagonal h (missing_pair ap one inj h hu ab cd p)

omit [DecidableEq G] in
theorem nondegenerate {t a b : G} (ft : Free T)
    (h : Four T t (t+a) (t+b) (t+a+b)) :
    a ≠ 0 ∧ b ≠ 0 ∧ a ≠ b ∧ a ≠ -b ∧ a+a ≠ 0 ∧ b+b ≠ 0 := by
  refine ⟨fun e => h.ab (by rw [e,add_zero]), fun e => h.ac (by rw [e,add_zero]),
          fun e => h.bc (by rw [e]), fun e => h.ad (by rw [e]; abel),?_,?_⟩
  · intro e
    exact h.ab.symm (ft _ h.hb _ h.ha _ h.hb (by
      rw [show t+a+(t+a) = t+t+(a+a) by abel,e,add_zero])).1
  · intro e
    exact h.ac.symm (ft _ h.hc _ h.ha _ h.hc (by
      rw [show t+b+(t+b) = t+t+(b+b) by abel,e,add_zero])).1

end AbelianFour
