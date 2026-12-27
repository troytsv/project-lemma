module

public import Lemma038.RecPartner
public import Lemma038.RecCensus
public import Lemma038.StableSharp

@[expose] public section

/-! Refine Fund.pay at its only triple branch. The sum z is the original
output, recovered as y+j by the marked row rather than by the number of
representations alone. -/
namespace AbelianFour.Stability.Recognition
open AbelianTriple Finset Fund
variable {G : Type*} [AddCommGroup G] [DecidableEq G] {S T : Finset G} {r x i j k d : G}

def Assigned (S T : Finset G) (x : G) : Prop :=
  PaidOne S T x ∨ ∃ z, TriplePay S T z x ∧
    ∃ y ∈ S, ∃ s ∈ T, Single S T y s ∧ Transfer S T y s z

private lemma oriented (ap : Free S) (ft : Free T) (sep : Separate T)
    (h : Four T i j k d) (hi : r+i ∈ S) (hj : r+j ∈ S) (hk : r+k ∈ S)
    (kk : r+k+k-d ∈ S) (hd : r+d ∉ S) (jm : r+i+i+d-j-j ∉ S)
    (jd : r+i+d-j ∈ S) (kd : r+i+d-k ∈ S)
    (no : r+i+d-j+(k-d) ∉ S) :
    ∃ y ∈ S, ∃ s ∈ T, Single S T y s ∧ Transfer S T y s (r+i+d) := by
  let y := r+i+d-j
  have jd' : y ∈ S := jd
  have j0 : y+(j-d) ∈ S := by rwa [show y+(j-d) = r+i by unfold y; abel]
  have jk : y+(j-k) ∈ S := by rwa [show y+(j-k) = r+i+d-k by unfold y; abel]
  have ji : y+(j-i) ∉ S := by rwa [show y+(j-i) = r+d by unfold y; abel]
  have ij : y+(i-j) ∉ S := by rwa [show y+(i-j) = r+i+i+d-j-j by unfold y; abel]
  have id0 : y+(i-d) ∉ S := by
    rw [show y+(i-d) = r+i+i-j by unfold y; abel]
    exact reflect ap h.ab.symm hi hj
  have kj : y+(k-j) ∉ S := opposite ap jd' h.bc jk
  have mark : Mark S T y j := by
    refine ⟨?_,d,k,i,h.rot.swap,j0,jk,id0⟩
    intro p hp ne
    rcases h.cases p hp with e|e|e|e <;> subst p
    · exact ij
    · exact (ne rfl).elim
    · exact kj
    · exact opposite ap jd' h.bd j0
  have back : r+i+d = y+j := (sub_add_cancel _ _).symm
  by_cases live : y+(i-k) ∈ S
  · have reverse : y+(k-i) ∉ S := opposite ap jd' h.ac live
    have sing : Single S T y k := by
      intro p hp ne
      rcases h.cases p hp with e|e|e|e <;> subst p
      · exact reverse
      · exact kj
      · exact (ne rfl).elim
      · exact no
    have nf := partner_not_full ap sep h hj hk jd kd live
    have small := live_slot ap ft h jd' jk live nf
    exact ⟨y,jd',k,h.hc,sing,sing,small,j,mark,back⟩
  · have sing : Single S T y i := by
      intro p hp ne
      rcases h.cases p hp with e|e|e|e <;> subst p
      · exact (ne rfl).elim
      · exact ij
      · exact live
      · exact id0
    have small := absent_slot ap ft h kk jd kd no ji j0
    exact ⟨y,jd',i,h.ha,sing,sing,small,j,mark,back⟩

omit [DecidableEq G] in
private lemma indexed (h : Four T i j k d) (hi : r+i ∈ S)
    (ii : r+i+i-d ∈ S) (hd : r+d ∉ S)
    (jj : r+i+i+d-j-j ∉ S) (kk : r+i+i+d-k-k ∉ S)
    (jd : r+i+d-j ∈ S) (kd : r+i+d-k ∈ S) : TriplePay S T (r+i+d) (r+i) := by
  let z := r+i+d
  have no : z-i ∉ S := by rwa [show z-i=r+d by unfold z; abel]
  have yes : z-d ∈ S := by rwa [show z-d=r+i by unfold z; abel]
  refine ⟨i,d,h.ha,h.hd,rfl,?_,?_⟩
  · intro p hp
    rcases h.cases p hp with e|e|e|e <;> subst p
    · exact iff_of_true no rfl
    · exact iff_of_false (not_not.mpr jd) h.ab.symm
    · exact iff_of_false (not_not.mpr kd) h.ac.symm
    · exact iff_of_false (not_not.mpr yes) h.ad.symm
  · intro p hp active
    rw [show z+i=r+i+i+d by unfold z; abel]
    rcases h.cases p hp with e|e|e|e <;> subst p
    · exact (no active).elim
    · exact iff_of_false jj h.bd
    · exact iff_of_false kk h.cd
    · rw [add_sub_cancel_right]
      exact iff_of_true ii rfl

lemma refine_fork (ap : Free S) (ft : Free T) (sep : Separate T) (h : Four T i j k d)
    (hi : r+i ∈ S) (hj : r+j ∈ S) (hk : r+k ∈ S)
    (full : Full S T (r+i)) : Assigned S T (r+i) := by
  have ii := double ap h hi hj hk (by
    intro sing
    obtain ⟨p,hp,ne,mem⟩ := full _ h.ha
    exact sing p hp ne mem)
  have hd : r+d ∉ S := fun live => reflect ap h.ad.symm hi live ii
  by_cases j0 : Single S T (r+j) j
  · exact .inl (first h hj hk hi ii hd j0)
  by_cases k0 : Single S T (r+k) k
  · exact .inl (first h.swap hk hj hi ii hd k0)
  have jj := double ap (front h) hj hi hk j0
  have kk := double ap (front h.swap) hk hi hj k0
  have jm := double_reflect ap ft h hi jj
  have km := double_reflect ap ft h.swap hi kk
  by_cases jd : r+i+d-j ∈ S
  · by_cases kd : r+i+d-k ∈ S
    · have trip := indexed h hi ii hd jm km jd kd
      refine .inr ⟨_,trip,?_⟩
      by_cases no : r+i+d-j+(k-d) ∉ S
      · exact oriented ap ft sep h hi hj hk kk hd jm jd kd no
      have other : r+i+d-k+(j-d) ∉ S := by
        intro u
        have v := not_not.mp no
        apply Rows.forbidden ap v hi _ u (by abel)
        rw [show r+i+d-j+(k-d) = r+i+(k-j) by abel]
        exact Rows.step_ne _ h.bc.symm
      exact oriented ap ft sep h.swap hi hk hj jj hd km kd jd other
    · exact .inl (asymm ap h hi hj hk ii jj kk hd jm km jd kd)
  · exact .inl (asymm ap h.swap hi hk hj ii kk jj hd km jm
      ((partners h full hd).resolve_left jd) jd)

theorem assign (ap : Free S) (ft : Free T) (sep : Separate T)
    (hx : x ∈ S) (full : Full S T x) (fork : Fork S T x) : Assigned S T x := by
  obtain ⟨i,j,k,d,h,a,b⟩ := fork
  let r := x-i
  have e : r+i=x := sub_add_cancel _ _
  have hj : r+j ∈ S := by rwa [show r+j=x+(j-i) by unfold r; abel]
  have hk : r+k ∈ S := by rwa [show r+k=x+(k-i) by unfold r; abel]
  rw [← e] at hx full ⊢
  exact refine_fork ap ft sep h hx hj hk full

theorem separated (ap : Free S) (ft : Free T) (n : T.card = 4) (sep : Separate T) :
    S.card ≤ 5 * (layer S T 1).card :=
  census ap n sep (sharp_budget ap ft n sep) (Transfer S T) inverse room
    (fun _ hx full fork => assign ap ft sep hx full fork)

end AbelianFour.Stability.Recognition
