import CapMove
import CapProof

namespace Route38
open Seven Finset Reflection019 Route7 Edge38

private theorem refuse {T : Chart} {p x y z : V} {t : ℤ}
    (size : T.length=7) (bad : Threat (labels T t p))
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
  simp only [Route7.refl,dot_minus,dot_times] at eq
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

theorem visit {next : List Region} {q : Task}
    (checked : checks next q = true) (safe : ∀ D ∈ next, Protected D) : Protected q.1 := by
  obtain ⟨S,r,cert⟩ := q
  intro t p bad req
  simp only [checks,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at checked
  obtain ⟨⟨⟨size,g⟩,links⟩,ls⟩ := checked
  obtain ⟨r,hr,ne,eq⟩ := force size bad req r g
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
      exact Route38.useLink (links m (List.mem_of_getElem? hm)) safe bad req
        (propagate ne eq (beq_iff_eq.mp hi))

theorem last_safe {b : ZoneSeven.Box} (ok : CapGrid.check b = true) : Protected (last b) := by
  intro t p bad _
  have eq : labels (last b).1 t p = ZoneSeven.support b.1 t p.1 p.2.1 := by
    ext z
    simp [labels,last,List.map_map,ZoneSeven.support,Function.comp_def,ev,dot,ZoneSeven.value,
      add_assoc]
  rw [eq] at bad
  exact CapGrid.sound _ _ _ ok t _ _ bad

def proven (Ds : List Region) := ∀ D ∈ Ds, Protected D

theorem merge {X Y : List Region} (x : proven X) (y : proven Y) : proven (X++Y) := by
  intro D h
  exact (List.mem_append.mp h).elim (x D) (y D)

theorem endPlanes {L : List ZoneSeven.Box} (ok : L.all CapGrid.check = true) :
    proven (L.map last) := by
  intro D h
  obtain ⟨b,hb,rfl⟩ := List.mem_map.mp h
  exact last_safe (List.all_eq_true.mp ok b hb)

theorem prepend {D : Region} {L : List Region} (x : Protected D) (y : proven L) :
    proven (D::L) := by
  intro E h
  rcases List.mem_cons.mp h with e|h
  · exact e.symm ▸ x
  · exact y _ h

theorem nil : proven [] := by intro D h; cases h

end Route38
