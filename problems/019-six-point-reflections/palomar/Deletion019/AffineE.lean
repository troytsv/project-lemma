module

public import Deletion019.CoverE
public import Deletion019.PhysicalLeaf

@[expose] public section

namespace Score27Pilot.E

private theorem zip_pair {α β : Type} {xs : List α} {ys : List β} {x : α}
    (hlen : ys.length = xs.length) (hx : x ∈ xs) :
    ∃ y, (x,y) ∈ xs.zip ys := by
  induction xs generalizing ys with
  | nil => simp at hx
  | cons a xs ih =>
    cases ys with
    | nil => simp at hlen
    | cons b ys =>
      simp only [List.length_cons,Nat.succ.injEq] at hlen
      rcases List.mem_cons.mp hx with rfl|h
      · exact ⟨b,by simp⟩
      · obtain ⟨y,hy⟩ := ih hlen h
        exact ⟨y,by simp [hy]⟩

theorem hits {r s : W} (hr : r ∈ first) (hs : s ∈ second) :
    ∃ xs ∈ candidates, fits r s xs = true := by
  have h := covers.2.2.2.2.2
  unfold tableFits at h
  simp only [Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at h
  obtain ⟨ws,hw⟩ := zip_pair h.1 hr
  have hw' := h.2 (r,ws) hw
  obtain ⟨i,hi⟩ := zip_pair hw'.1 hs
  have he : fits r s (candidates[i]?.getD []) = true := hw'.2 (s,i) hi
  cases hf : candidates[i]? with
  | none => simp [hf,fits] at he
  | some xs =>
    rw [hf] at he
    exact ⟨xs,List.mem_of_getElem? hf,he⟩

variable (K : Type) [Field K] [DecidableEq K]
def evalK (r : W) (x y : K) := (r.1 : K)*x+(r.2.1 : K)*y+(r.2.2 : K)

omit [DecidableEq K] in
private theorem cast_unit (p : ℕ) [CharP K p] (hp : p=0 ∨ 29 ≤ p)
    (d : ℤ) (hd : d ≠ 0) (hb : d.natAbs ≤ 18) : (d:K) ≠ 0 := by
  intro hz
  have h := (CharP.intCast_eq_zero_iff K p d).mp hz
  have hdvd : p ∣ d.natAbs := Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr h)
  have hn := Nat.le_of_dvd (Int.natAbs_pos.mpr hd) hdvd
  rcases hp with h0 | h29
  · rw [h0] at hdvd
    simp [hd] at hdvd
  · omega

theorem affine (p : ℕ) [CharP K p] (hp : p=0 ∨ 29 ≤ p) (x y : K)
    {r s : W} (hr : r ∈ first) (hs : s ∈ second)
    (er : evalK K r x y = 0) (es : evalK K s x y = 0) :
    ∃ xs ∈ candidates, ∃ t d : K, d ≠ 0 ∧
      points K xs = ({0,1,-4,x,x+2,y} : Finset K).image (fun w => t+d*w) := by
  obtain ⟨xs,hxs,h⟩ := hits hr hs
  unfold fits at h
  split at h
  · rename_i a b c e f g
    simp only [Bool.and_eq_true,bne_iff_ne,beq_iff_eq,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨⟨⟨hn,hb⟩,hd⟩,hbd⟩,hc⟩,hf⟩,hr'⟩,hs'⟩ := h
    have hnK := cast_unit K p hp _ hn hb
    have hdK := cast_unit K p hp _ hd hbd
    have hcK := congrArg (fun m : ℤ => (m : K)) hc
    have hfK := congrArg (fun m : ℤ => (m : K)) hf
    have er' := congrArg (fun m : ℤ => (m : K)) hr'
    have es' := congrArg (fun m : ℤ => (m : K)) hs'
    unfold ev at er' es'
    unfold det at hdK
    unfold evalK at er es
    push_cast at hnK hdK hcK hfK er' es'
    let d := (b:K)-a
    have eK : (e:K) = a+d*x := by
      apply mul_left_cancel₀ hdK
      dsimp [d]
      linear_combination (s.2.1 : K)*er' - (r.2.1 : K)*es' -
        ((b:K)-a)*(s.2.1 : K)*er + ((b:K)-a)*(r.2.1 : K)*es
    have gK : (g:K) = a+d*y := by
      apply mul_left_cancel₀ hdK
      dsimp [d]
      linear_combination (r.1 : K)*es' - (s.1 : K)*er' -
        ((b:K)-a)*(r.1 : K)*es + ((b:K)-a)*(s.1 : K)*er
    have h1 : (a:K)+d = b := by dsimp [d]; ring
    have h4 : (a:K)+d*(-4) = c := by rw [hcK]; dsimp [d]; ring
    have h2 : (a:K)+d*(x+2) = f := by rw [hfK,eK]; dsimp [d]; ring
    refine ⟨_,hxs,a,d,hnK,?_⟩
    simp only [points,List.toFinset_cons,List.toFinset_nil,Finset.image_insert,Finset.image_empty,
      Finset.image_singleton,mul_zero,add_zero,mul_one,h1,h4,h2,eK.symm,gK.symm]
    rfl
  · contradiction

#print axioms hits
#print axioms affine
end Score27Pilot.E
