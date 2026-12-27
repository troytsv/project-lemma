module

public import Lemma038.FourArrows

@[expose] public section

/-! A collision of two incoming arrows at a row would make a singleton. -/
namespace AbelianFour
open AbelianTriple
variable {G : Type*} [AddCommGroup G] {S T : Finset G} {r z i j k d : G}

omit [AddCommGroup G] in
private lemma front (h : Four T i j k d) : Four T j i k d :=
  ⟨h.hb,h.ha,h.hc,h.hd,h.ab.symm,h.bc,h.bd,h.ac,h.ad,h.cd,
    fun t ht => by have := h.cases t ht; tauto⟩

private lemma fourth (one : OneOut S T) (h : Four T i j k d)
    (hi : z-i ∈ S) (hj : z-j ∉ S) (hk : z-k ∉ S) : z-d ∈ S := by
  obtain ⟨u,⟨hu,ne,p⟩,_⟩ := one _ hi i h.ha
  rw [show z-i+(i-u) = z-u by abel] at p
  rcases h.cases u hu with e|e|e|e <;> subst u
  · exact (ne rfl).elim
  · exact (hj p).elim
  · exact (hk p).elim
  · exact p

private lemma reflect (ap : Free S) (ne : j ≠ i)
    (hi : r+i ∈ S) (hj : r+j ∈ S) : r+i+i-j ∉ S :=
  fun hv => Rows.forbidden ap hj hi (fun e => ne (add_left_cancel e)) hv (by abel)

/-- Of the four possible rows for r+2i, two are excluded by reflection in r+i. -/
private lemma doubled (ap : Free S) (one : OneOut S T) (h : Four T i j k d)
    (hi : r+i ∈ S) (hj : r+j ∈ S) (hk : r+k ∈ S) : r+i+i-d ∈ S :=
  fourth one h (by simpa only [add_sub_cancel_right] using hi)
    (reflect ap h.ab.symm hi hj) (reflect ap h.ac.symm hi hk)

private lemma reflected_double (ap : Free S) (ft : Free T) (h : Four T i j k d)
    (hi : r+i ∈ S) (hjj : r+j+j-d ∈ S) : r+i+i+d-j-j ∉ S := by
  intro bad
  have ne : r+j+j-d ≠ r+i := by
    intro e
    have p : i+d = j+j := by
      apply add_left_cancel (a := r)
      calc
        r+(i+d) = r+i+d := by abel
        _ = (r+j+j-d)+d := congrArg (· + d) e.symm
        _ = r+(j+j) := by abel
    exact h.ab (ft _ h.ha _ h.hb _ h.hd p).1
  exact Rows.forbidden ap hjj hi ne bad (by abel)

/-- If column j can partner d, two forced double sums give a second partner k. -/
private lemma flip (ap : Free S) (ft : Free T) (one : OneOut S T)
    (h : Four T i j k d) (hi : r+i ∈ S) (hj : r+j ∈ S) (hk : r+k ∈ S)
    (live : r+i+(d-j) ∈ S) : r+i+(d-k) ∈ S := by
  have h2j := doubled ap one (front h) hj hi hk
  have h2k := doubled ap one (front h.swap) hk hi hj
  have h1 : r+i+i+d-j-k ∈ S := by
    apply fourth one (h.rot.swap.rot.rot.rot : Four T i j d k)
    · rwa [show r+i+i+d-j-i = r+i+(d-j) by abel]
    · exact reflected_double ap ft h hi h2j
    · rw [show r+i+i+d-j-d = r+i+i-j by abel]
      exact reflect ap h.ab.symm hi hj
  rw [show r+i+(d-k) = r+i+i+d-k-i by abel]
  apply fourth one h.rot
  · rwa [show r+i+i+d-k-j = r+i+i+d-j-k by abel]
  · exact reflected_double ap ft h.swap hi h2k
  · rw [show r+i+i+d-k-d = r+i+i-k by abel]
    exact reflect ap h.ac.symm hi hk

private lemma forbidden_fork (ap : Free S) (ft : Free T) (one : OneOut S T)
    (h : Four T i j k d) (hi : r+i ∈ S) (hj : r+j ∈ S) (hk : r+k ∈ S) : False := by
  have vanish : r+d ∉ S := by
    intro hd
    exact reflect ap h.ad.symm hi hd (doubled ap one h hi hj hk)
  obtain ⟨u,⟨hu,ne,p⟩,only⟩ := one _ hi d h.hd
  rcases h.cases u hu with e|e|e|e <;> subst u
  · exact vanish (by rwa [show r+i+(d-i)=r+d by abel] at p)
  · exact h.bc.symm (only k ⟨h.hc,h.cd,flip ap ft one h hi hj hk p⟩)
  · exact h.bc (only j ⟨h.hb,h.bd,flip ap ft one h.swap hi hk hj p⟩)
  · exact ne rfl

theorem no_fork (ap : Free S) (ft : Free T) (n : T.card = 4)
    (one : OneOut S T) : NoFork S T := by
  intro x hx a ha b hb c hc ba ca u v
  by_contra bc
  obtain ⟨l,h⟩ := four_extend n ha hb hc ba.symm ca.symm bc
  refine forbidden_fork (r := x-a) ap ft one h ?_ ?_ ?_
  · simpa only [sub_add_cancel] using hx
  · rwa [show x-a+b = x+(b-a) by abel]
  · rwa [show x-a+c = x+(c-a) by abel]

end AbelianFour
