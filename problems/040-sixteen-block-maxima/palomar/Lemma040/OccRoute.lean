module

public import Lemma040.OccNormalize
public import Lemma040.Direct

@[expose] public section

namespace Cov.Occ

open Pack Cone Road Transport

/-- The ordinary four-layer coverage test, with a plane excusing exactly
    those additions which have a decreasing transposition. -/
def complete (A cuts links : List Nat) : Bool :=
  let u := layer 16 4
  (u &&& (excluded A ||| (forbidden A ||| (region A cuts ||| marks (links.map low))))) == u

def check (A : List Nat) (s : Tree) (cuts links : List Nat) : Bool :=
  complete A cuts links && links.all (Road.imageOK A s)

/-- The result is a disjunction. An entry in a cone still requires a separate
    argument for its exclusion. The cut word is not truncated to its mask. -/
def Covered (A cuts : List Nat) (goals : List (List Nat)) : Prop :=
  ∀ x, Good A x →
    (∃ n ∈ cuts, dominates A x (low n)) ∨ ∃ T ∈ goals, Renamed (x :: A) T

theorem route {A s cuts links} (ok : check A s cuts links = true) :
    Covered A cuts s.rows := by
  intro x gx
  obtain ⟨y,g,initial,_,r,same⟩ := normalize gx
  obtain ⟨allx,images⟩ := Bool.and_eq_true_iff.mp ok
  have hit : (layer 16 4).testBit y = true := by
    rw [← g.1.2]; exact layer_hit g.1.1
  have sorted : (forbidden A).testBit y = false :=
    Bool.eq_false_iff.mpr (fun b => initial_iff.mp initial ((forbidden_iff g.1.1).mp b))
  have eq := congrArg (fun a : Nat => a.testBit y) (eq_of_beq allx)
  change (layer 16 4 &&& (excluded A ||| (forbidden A |||
    (region A cuts ||| marks (links.map low))))).testBit y = (layer 16 4).testBit y at eq
  simp only [Nat.testBit_and, Nat.testBit_or, excluded_spec g, sorted, hit, Bool.true_and,
             Bool.false_or, Bool.or_eq_true] at eq
  rcases eq with cone | image
  · obtain ⟨n,hn,dom⟩ := in_region cone
    exact .inl ⟨n,hn,fun a ha => (same a ha) ▸ dom a ha⟩
  obtain ⟨n, hn, rfl⟩ := List.mem_map.mp (marks_hit image)
  obtain ⟨T, ht, rel⟩ := Road.image (List.all_eq_true.mp images n hn)
  exact .inr ⟨T,ht,r.trans rel⟩

/-- A consumer may rule out the dominating cones by an entirely independent
    argument. The consumer sees the actual addition and the original parent
    in their original order, whether that addition is initial or not. -/
theorem Covered.select {A cuts goals} (step : Covered A cuts goals)
    {x : Nat} (gx : Good A x)
    (live : ∀ n ∈ cuts, ¬ dominates A x (low n)) :
    ∃ T ∈ goals, Renamed (x :: A) T := by
  rcases step x gx with ⟨n,hn,hit⟩ | ok
  · exact False.elim (live n hn hit)
  exact ok

/-- Transport an arbitrary ordered copy to this parent, keeping the added
    mask distinguished. The remaining rows may have been reordered. -/
theorem align {U A : List Nat} {x : Nat} (r : Renamed U A) (hu : Rows U) (ha : Rows A)
    (gx : Good U x) :
    ∃ f, Bij f ∧ Good A (push f x) ∧ pull f (push f x) = x ∧
      (A.map (pull f)).Perm U ∧ Renamed (x :: U) (push f x :: A) := by
  obtain ⟨f,bd,inj,sur,ua,au⟩ := r
  have b : Bij f := ⟨bd,inj,sur⟩
  have back : pull f (push f x) = x := inverse gx.1.1 (fun _ h => sendBit b x h)
  have perm : (A.map (pull f)).Perm U := by
    apply (List.perm_ext_iff_of_nodup (map_unique ha.1 (pull f) ?_) hu.1).mpr
    · intro z
      constructor
      · intro h
        obtain ⟨a, h, e⟩ := List.mem_map.mp h
        obtain ⟨t, ht, rel⟩ := au a h
        rwa [← e, inverse (hu.2 t ht) rel]
      intro h
      obtain ⟨a, h', rel⟩ := ua z h
      exact List.mem_map.mpr ⟨a, h', inverse (hu.2 z h) rel⟩
    intro i j hi hj e
    apply low_ext (ha.2 i hi) (ha.2 j hj)
    intro l hl
    obtain ⟨k, hk, rfl⟩ := sur _ hl
    rw [← pullBit f i hk, ← pullBit f j hk, e]
  refine ⟨f,b,⟨⟨below _, (push_count b x).trans gx.1.2⟩,?_,?_⟩,back,perm,
    ⟨f,bd,inj,sur,?_,?_⟩⟩
  · intro h
    exact gx.2.1 (perm.mem_iff.mp (List.mem_map.mpr ⟨_,h,back⟩))
  · intro a ha'
    obtain ⟨t, ht, rel⟩ := au a ha'
    obtain ⟨i,hi,xi,ti⟩ := gx.2.2 t ht
    exact ⟨f i, bd i hi, (sendBit b x hi).symm.trans xi, (rel i hi).symm.trans ti⟩
  · intro a h
    rcases List.mem_cons.mp h with e | h'
    · subst a
      exact ⟨_,.head _,fun _ hi => sendBit b x hi⟩
    obtain ⟨t,ht,rel⟩ := ua a h'
    exact ⟨t,.tail _ ht,rel⟩
  intro a h
  rcases List.mem_cons.mp h with e | h'
  · subst a
    exact ⟨_,.head _,fun _ hi => sendBit b x hi⟩
  obtain ⟨t,ht,rel⟩ := au a h'
  exact ⟨t,.tail _ ht,rel⟩

theorem Covered.fromCopy {A cuts goals} (step : Covered A cuts goals)
    {U : List Nat} {x : Nat} (r : Renamed U A) (hu : Rows U) (ha : Rows A) (gx : Good U x)
    (live : ∀ f, Bij f → Good A (push f x) → pull f (push f x) = x →
      (A.map (pull f)).Perm U → ∀ n ∈ cuts, ¬ dominates A (push f x) (low n)) :
    ∃ T ∈ goals, Renamed (x :: U) T := by
  obtain ⟨f,b,g,back,perm,aug⟩ := align r hu ha gx
  obtain ⟨T,ht,e⟩ := step.select g (live f b g back perm)
  exact ⟨T,ht,aug.trans e⟩

end Cov.Occ
