module

public import Lemma028.SevenMove
public import Lemma028.PlaneSound

@[expose] public section

namespace Route7
open Seven Finset Reflection019

theorem labels_eq (T : Chart) (t : ℤ) (p : V) :
    labels T t p = T.toFinset.image (ev t p) := by
  ext x
  simp [labels]

private theorem refuse {T : Chart} {p x y z : V} {t : ℤ}
    (size : T.length=7) (bad : Bad (labels T t p))
    (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T) (ne : x ≠ y)
    (eq : dot p (minus (refl x y) z)=0) : False := by
  have n := bad.n
  rw [labels_eq] at n
  have inj : Set.InjOn (ev t p) (T.toFinset : Set V) := by
    apply card_image_iff.mp
    apply le_antisymm card_image_le
    exact (List.toFinset_card_le T).trans_eq (size.trans n.symm)
  have mem (a : V) (ha : a ∈ T) : ev t p a ∈ labels T t p :=
    List.mem_toFinset.mpr (List.mem_map_of_mem ha)
  apply ne
  apply inj (List.mem_toFinset.mpr hx) (List.mem_toFinset.mpr hy)
  symm
  apply bad.ap _ (mem y hy) _ (mem x hx) _ (mem z hz)
  simp only [refl,dot_minus,dot_times] at eq
  unfold ev
  omega

private theorem match_address {T rs : Chart} {links : List Link} {is : List ℕ}
    (h : addresses T links rs is = true) {r : V} (hr : r ∈ rs) :
    ∃ i, address T links r i = true := by
  induction rs generalizing is with
  | nil => simp at hr
  | cons x xs ih =>
    cases is with
    | nil => cases h
    | cons i is =>
      rw [addresses,Bool.and_eq_true] at h
      rcases List.mem_cons.mp hr with hr|hr
      · exact ⟨i,hr.symm ▸ h.1⟩
      · exact ih h.2 hr

/-- A complete check of one node. All omitted directions must either force
a forbidden progression or lead to an already checked child. -/
theorem visit {next : List Region} {S : Region} {cert : ProofData}
    (checked : verify next S cert = true) (safe : ∀ D ∈ next, Safe D) : Safe S := by
  intro t p bad req
  simp only [verify,Bool.and_eq_true,beq_iff_eq,decide_eq_true_eq,List.all_eq_true] at checked
  obtain ⟨⟨⟨⟨size,pos⟩,g⟩,links⟩,ls⟩ := checked
  have req' : need (S.2-1+1) (S.1.map (ev t p)) := by rwa [Nat.sub_add_cancel pos]
  obtain ⟨r,hr,ne,eq⟩ := kill bad req' g
  obtain ⟨i,hi⟩ := match_address ls hr
  rw [address,ite_eq_right (fun e => ne (beq_iff_eq.mp e))] at hi
  split at hi
  · split at hi
    · rename_i x y z hx hy hz
      obtain ⟨xy,h⟩ := Bool.and_eq_true_iff.mp hi
      exact refuse size bad (List.mem_of_getElem? hx) (List.mem_of_getElem? hy)
        (List.mem_of_getElem? hz) (bne_iff_ne.mp xy)
        (propagate ne eq (beq_iff_eq.mp h))
    · contradiction
  · split at hi
    · contradiction
    · rename_i m hm
      exact useLink (links m (List.mem_of_getElem? hm)) safe bad req
        (propagate ne eq (beq_iff_eq.mp hi))

theorem last_safe {b : ZoneSeven.Box} (ok : ZoneSeven.planeCheck b = true) : Safe (last b) := by
  intro t p bad _
  have eq : labels (last b).1 t p = ZoneSeven.support b.1 t p.1 p.2.1 := by
    ext z
    simp [labels,last,List.map_map,ZoneSeven.support,Function.comp_def,ev,dot,ZoneSeven.value,
      add_assoc]
  rw [eq] at bad
  exact ZoneSeven.sound _ _ _ ok t _ _ bad

def done (Ds : List Region) := ∀ D ∈ Ds, Safe D

theorem concatenate {X Y : List Region} (x : done X) (y : done Y) : done (X++Y) := by
  intro D h
  exact (List.mem_append.mp h).elim (x D) (y D)

theorem planes {L : List ZoneSeven.Box} (ok : L.all ZoneSeven.planeCheck = true) :
    done (L.map last) := by
  intro D h
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
  exact last_safe (List.all_eq_true.mp ok b hb)

theorem passed {next : List Region} {L : List (Region × ProofData)}
    (child : done next) (ok : batch next L = true) : done (L.map Prod.fst) := by
  intro D h
  obtain ⟨w,hw,rfl⟩ := List.mem_map.mp h
  exact visit (List.all_eq_true.mp ok w hw) child

end Route7
