module

public import Lemma038.RecRoom

@[expose] public section

/-! Which singleton can take the full charge? All rows and arrows stay in
the original coordinates. The missing fourth shift is called d. -/
namespace AbelianFour.Stability.Recognition
open AbelianTriple Finset
variable {G : Type*} [AddCommGroup G] {S T : Finset G} {r i j k d y : G}

private lemma other_end (ap : Free S) (sep : Separate T) (h : Four T i j k d)
    (hk : r+k ∈ S) (jd : r+i+d-j ∈ S) :
    r+i+d-j+(i-k)+(d-j) ∉ S := by
  have ne : r+k ≠ r+i+d-j := by
    intro e
    have eq : i-j = k-d := by
      calc
        _ = (r+i+d-j)-(r+d) := by abel
        _ = k-d := by rw [← e]; abel
    exact h.ac (sep i h.ha j h.hb k h.hc d h.hd h.ab eq).1
  exact fun m => Rows.forbidden ap hk jd ne m (by abel)

lemma partner_not_full (ap : Free S) (sep : Separate T) (h : Four T i j k d)
    (hj : r+j ∈ S) (hk : r+k ∈ S)
    (jd : r+i+d-j ∈ S) (kd : r+i+d-k ∈ S)
    (live : r+i+d-j+(i-k) ∈ S) : ¬ Full S T (r+i+d-j+(i-k)) := by
  let w := r+i+d-j+(i-k)
  have ji : w+(j-i) ∈ S := by rwa [show w+(j-i) = r+i+d-k by unfold w; abel]
  have ki : w+(k-i) ∈ S := by rwa [show w+(k-i) = r+i+d-j by unfold w; abel]
  have dj : w+(d-j) ∉ S := other_end ap sep h hk jd
  have dk : w+(d-k) ∉ S := by
    rw [show w+(d-k) = r+i+d-k+(i-j)+(d-k) by unfold w; abel]
    exact other_end ap sep h.swap hj kd
  intro full
  have di : w+(d-i) ∈ S := by
    obtain ⟨p,hp,ne,t⟩ := full d h.hd
    rcases h.cases p hp with eq|eq|eq|eq <;> subst p
    · exact t
    · exact (dj t).elim
    · exact (dk t).elim
    · exact (ne rfl).elim
  obtain ⟨p,hp,ne,t⟩ := full i h.ha
  rcases h.cases p hp with eq|eq|eq|eq <;> subst p
  · exact ne rfl
  · exact opposite ap live h.ab t ji
  · exact opposite ap live h.ac t ki
  · exact opposite ap live h.ad t di

lemma absent_slot (ap : Free S) (ft : Free T) (h : Four T i j k d)
    (kk : r+k+k-d ∈ S) (jd : r+i+d-j ∈ S) (kd : r+i+d-k ∈ S)
    (no : r+i+d-j+(k-d) ∉ S) (ji : r+i+d-j+(j-i) ∉ S)
    (d0 : r+i+d-j+(j-d) ∈ S) [DecidableEq G] :
    (Vslot S T (r+i+d-j) i).card ≤ 1 := by
  let y := r+i+d-j
  have jk : y+(j-k) ∈ S := by rwa [show y+(j-k) = r+i+d-k by unfold y; abel]
  have hk : Four T i k d j := Fund.last h.swap
  apply at_most_one ap ft jd hk
  · intro v
    rcases v.either hk with (f|e)|(f|e)
    · exact f
    · exact (no e.sole.2.1).elim
    · exact (ji f.right).elim
    · exact (opposite ap jd h.bc jk e.sole.2.1).elim
  · intro f v
    have g := first_forced hk.swap v f.right ji
    have mid : y+(d-i)+(d-i)-(j-i) = y+(k-i) :=
      (ap _ g.roof _ f.left _ kk (by abel)).1
    have eq : j+k = d+d := by
      calc
        _ = (y+(k-i))-y+i+j := by abel
        _ = d+d := by rw [← mid]; abel
    exact h.bd (ft _ h.hb _ h.hd _ h.hc eq).1
  · exact .inr (two_targets h jk d0 ji)

lemma live_slot (ap : Free S) (ft : Free T) (h : Four T i j k d)
    (hy : y ∈ S) (jk : y+(j-k) ∈ S)
    (ik : y+(i-k) ∈ S)
    (nf : ¬ Full S T (y+(i-k))) [DecidableEq G] :
    (Vslot S T y k).card ≤ 1 := by
  have hk : Four T k j i d := Fund.front (Fund.front h).swap
  have off : ¬ V S T y k i := fun v => nf (first_full h.hc v ik)
  refine at_most_one ap ft hy hk ?_ (fun _ => off) (.inl off)
  intro v
  rcases v.either hk with (f|e)|(f|e)
  · exact f
  · exact (hk.ac (e.sole.2.2 k hk.ha hk.ab.symm jk)).elim
  · exact (f.absent ik).elim
  · exact (hk.ad (e.sole.2.2 k hk.ha hk.ab.symm jk)).elim

end AbelianFour.Stability.Recognition
