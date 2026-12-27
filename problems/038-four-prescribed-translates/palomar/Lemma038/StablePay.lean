module

public import Lemma038.StableFork

@[expose] public section

/-! The two remaining geometries of a fork. -/
namespace AbelianFour.Stability
open AbelianTriple Finset
variable {G : Type*} [AddCommGroup G] {S T : Finset G} {r x i j k d : G}

namespace Fund

lemma second (ap : Free S) (h : Four T i j k d)
    (hi : r+i ∈ S) (hj : r+j ∈ S) (hk : r+k ∈ S)
    (ii : r+i+i-d ∈ S) (jj : r+j+j-d ∈ S) (hd : r+d ∉ S)
    (jm : r+i+i+d-j-j ∉ S) (jd : r+i+d-j ∈ S) (kd : r+i+d-k ∉ S)
    (w : r+i+i+d-j-k ∉ S) : PaidOne S T (r+i) := by
  let y := r+i+d-j
  have sing : Single S T y i := by
    intro p hp ne
    unfold y
    rcases h.cases p hp with e|e|e|e <;> subst p
    · exact (ne rfl).elim
    · rwa [show r+i+d-j+(i-j)=r+i+i+d-j-j by abel]
    · rwa [show r+i+d-j+(i-k)=r+i+i+d-j-k by abel]
    · rw [show r+i+d-j+(i-d)=r+i+i-j by abel]
      exact reflect ap h.ab.symm hi hj
  have sole : Sole S T y j d := by
    unfold y
    refine ⟨h.bd, ?_, ?_⟩
    · rwa [show r+i+d-j+(j-d)=r+i by abel]
    intro p hp ne row
    rcases h.cases p hp with e|e|e|e <;> subst p
    · rw [show r+i+d-j+(j-i)=r+d by abel] at row
      exact (hd row).elim
    · exact (ne rfl).elim
    · rw [show r+i+d-j+(j-k)=r+i+d-k by abel] at row
      exact (kd row).elim
    · rfl
  refine ⟨y,jd,i,h.ha,sing,j,h.hb,d,k,last h,Or.inr ⟨sole,Or.inl ⟨?_,?_⟩⟩⟩
  · unfold y
    abel
  unfold y
  constructor
  · rwa [show r+i+d-j+(j-i)-(d-i)=r+i by abel]
  · rwa [show r+i+d-j+(j-i)+(j-i)-(d-i)=r+j by abel]
  · rwa [show r+i+d-j+(j-i)+(j-i)+(j-i)-(d-i)-(d-i)=r+j+j-d by abel]
  · rwa [show r+i+d-j+(j-i)-(d-i)-(d-i)=r+i+i-d by abel]
  · rwa [show r+i+d-j+(j-i)-(d-i)+(k-i)=r+k by abel]

lemma third (ap : Free S) (h : Four T i j k d)
    (hi : r+i ∈ S) (hj : r+j ∈ S) (hk : r+k ∈ S)
    (ii : r+i+i-d ∈ S) (kk : r+k+k-d ∈ S) (hd : r+d ∉ S)
    (jm : r+i+i+d-j-j ∉ S) (km : r+i+i+d-k-k ∉ S)
    (jd : r+i+d-j ∈ S) (kd : r+i+d-k ∉ S)
    (w : r+i+i+d-j-k ∈ S) : PaidOne S T (r+i) := by
  let y := r+i+i+d-j-k
  have sing : Single S T y j := by
    intro p hp ne
    unfold y
    rcases h.cases p hp with e|e|e|e <;> subst p
    · rwa [show r+i+i+d-j-k+(j-i)=r+i+d-k by abel]
    · exact (ne rfl).elim
    · rwa [show r+i+i+d-j-k+(j-k)=r+i+i+d-k-k by abel]
    · rw [show r+i+i+d-j-k+(j-d)=r+i+i-k by abel]
      exact reflect ap h.ac.symm hi hk
  have sole : Sole S T y k i := by
    unfold y
    refine ⟨h.ac.symm, ?_, ?_⟩
    · rwa [show r+i+i+d-j-k+(k-i)=r+i+d-j by abel]
    intro p hp ne row
    rcases h.cases p hp with e|e|e|e <;> subst p
    · rfl
    · rw [show r+i+i+d-j-k+(k-j)=r+i+i+d-j-j by abel] at row
      exact (jm row).elim
    · exact (ne rfl).elim
    · rw [show r+i+i+d-j-k+(k-d)=r+i+i-j by abel] at row
      exact (reflect ap h.ab.symm hi hj row).elim
  refine ⟨y,w,j,h.hb,sing,k,h.hc,i,d,(front h).swap,Or.inr ⟨sole,Or.inr ⟨?_,?_⟩⟩⟩
  · unfold y
    abel
  unfold y
  constructor
  · rwa [show r+i+i+d-j-k+(k-j)-(i-j)=r+i+d-j by abel]
  · rwa [show r+i+i+d-j-k+(k-j)-(i-j)-(d-j)=r+i by abel]
  · rwa [show r+i+i+d-j-k+(k-j)+(k-j)-(i-j)-(i-j)-(d-j)=r+k by abel]
  · rwa [show r+i+i+d-j-k+(k-j)+(k-j)+(k-j)-(i-j)-(i-j)-(d-j)-(d-j)=r+k+k-d by abel]
  · rwa [show r+i+i+d-j-k+(k-j)-(d-j)-(d-j)=r+i+i-d by abel]
  · rwa [show r+i+i+d-j-k+(k-j)-(i-j)-(i-j)=r+d by abel]

lemma asymm (ap : Free S) (h : Four T i j k d)
    (hi : r+i ∈ S) (hj : r+j ∈ S) (hk : r+k ∈ S)
    (ii : r+i+i-d ∈ S) (jj : r+j+j-d ∈ S) (kk : r+k+k-d ∈ S) (hd : r+d ∉ S)
    (jm : r+i+i+d-j-j ∉ S) (km : r+i+i+d-k-k ∉ S)
    (jd : r+i+d-j ∈ S) (kd : r+i+d-k ∉ S) : PaidOne S T (r+i) := by
  by_cases w : r+i+i+d-j-k ∈ S
  · exact third ap h hi hj hk ii kk hd jm km jd kd w
  · exact second ap h hi hj hk ii jj hd jm jd kd w

lemma partners (h : Four T i j k d) (full : Full S T (r+i)) (hd : r+d ∉ S) :
    r+i+d-j ∈ S ∨ r+i+d-k ∈ S := by
  obtain ⟨p,hp,ne,mem⟩ := full _ h.hd
  rw [← add_sub_assoc] at mem
  rcases h.cases p hp with e|e|e|e <;> subst p
  · rw [show r+i+d-i=r+d by abel] at mem
    exact (hd mem).elim
  · exact .inl mem
  · exact .inr mem
  · exact (ne rfl).elim

lemma pay [DecidableEq G] (ap : Free S) (ft : Free T) (h : Four T i j k d)
    (hi : r+i ∈ S) (hj : r+j ∈ S) (hk : r+k ∈ S)
    (full : Full S T (r+i)) : Paid S T (r+i) := by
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
    · exact triple h hi ii hd jm km jd kd
    · exact .inl (asymm ap h hi hj hk ii jj kk hd jm km jd kd)
  · exact .inl (asymm ap h.swap hi hk hj ii kk jj hd km jm
      ((partners h full hd).resolve_left jd) jd)

end Fund

theorem fork_pays [DecidableEq G] (ap : Free S) (ft : Free T)
    (hx : x ∈ S) (full : Full S T x) (fork : Fork S T x) : Paid S T x := by
  obtain ⟨i,j,k,d,h,a,b⟩ := fork
  let r := x-i
  have e : r+i=x := sub_add_cancel _ _
  have hj : r+j ∈ S := by rwa [show r+j=x+(j-i) by unfold r; abel]
  have hk : r+k ∈ S := by rwa [show r+k=x+(k-i) by unfold r; abel]
  rw [← e] at hx full ⊢
  exact Fund.pay ap ft h hx hj hk full

end AbelianFour.Stability
