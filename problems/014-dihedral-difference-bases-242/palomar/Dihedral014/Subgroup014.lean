module

public import Dihedral014.Representation014

@[expose] public section

namespace Dihedral014
open DihedralGroup

private theorem fibre_size (q : F) :
    (Finset.univ.filter (fun x : Z => red x = q)).card = 11 := by
  revert q
  decide +kernel

/-- A size-23 basis whose rotations form any one coset of the subgroup of
order 11 would contradict the finite normalized obstruction. -/
theorem subgroup_bridge (rejected : ∀ d, Normalized014.Missing d)
    (S : Finset (DihedralGroup 121)) (size : S.card = 23) (q : F)
    (hrot : ∀ i : Z, r i ∈ S ↔ red i = q) : ¬ DihedralSquare.IsDifferenceBasis S := by
  classical
  intro covers
  let A := Finset.univ.filter (fun x : Z => red x = q)
  let B := Finset.univ.filter (fun x : Z => sr x ∈ S)
  have mb (x : Z) : x ∈ B ↔ sr x ∈ S := by simp [B]
  let er : Z ↪ DihedralGroup 121 := ⟨r, fun _ _ h => r.inj h⟩
  let es : Z ↪ DihedralGroup 121 := ⟨sr, fun _ _ h => sr.inj h⟩
  have split : A.map er ∪ B.map es = S := by
    ext v
    cases v with
    | r i =>
      simp [A,B,er,es,hrot]
      constructor
      · rintro ⟨a,ha,he⟩
        exact r.inj he ▸ ha
      · exact fun h => ⟨i,h,rfl⟩
    | sr i =>
      simp [A,B,er,es]
      constructor
      · rintro ⟨a,ha,he⟩
        exact sr.inj he ▸ ha
      · exact fun h => ⟨i,h,rfl⟩
  have disj : Disjoint (A.map er) (B.map es) := by
    rw [Finset.disjoint_left]
    rintro g hg hs
    obtain ⟨x,_,rfl⟩ := Finset.mem_map.mp hg
    obtain ⟨y,_,h⟩ := Finset.mem_map.mp hs
    cases h
  have card : B.card = 12 := by
    rw [← split,Finset.card_union_of_disjoint disj,Finset.card_map,Finset.card_map] at size
    have hh : A.card = 11 := fibre_size q
    omega
  apply normalized_refutes rejected card
  · intro t
    let u : Z := (t-q).val
    have hu : red u = t-q := by simp [u]
    obtain ⟨a,ha,b,hb,hab⟩ := covers (sr u)
    cases a with
    | r i =>
      cases b with
      | r j => simp at hab
      | sr j =>
        have h := congrArg red (sr.inj (by simpa only [inv_sr, r_mul_sr] using hab))
        rw [map_sub,hu,(hrot i).1 ha] at h
        exact ⟨j,(mb j).2 hb,sub_left_inj.mp h⟩
    | sr i =>
      cases b with
      | r j =>
        have eq : i - j = u := by
          simpa [sub_eq_add_neg] using sr.inj (by simpa only [inv_r, sr_mul_r] using hab)
        have h := congrArg red eq
        rw [map_sub,hu,(hrot j).1 hb] at h
        exact ⟨i,(mb i).2 ha,sub_left_inj.mp h⟩
      | sr j => simp at hab
  · intro d hd
    obtain ⟨a,ha,b,hb,hab⟩ := covers (r d)
    cases a with
    | r i =>
      cases b with
      | r j =>
        have eq : i-j = d := by
          simpa [sub_eq_add_neg] using r.inj (by simpa only [inv_r, r_mul_r] using hab)
        have h := congrArg red eq
        rw [map_sub,(hrot i).1 ha,(hrot j).1 hb,sub_self] at h
        exact (hd h.symm).elim
      | sr j => simp at hab
    | sr i =>
      cases b with
      | r j => simp at hab
      | sr j =>
        exact ⟨j,(mb j).2 hb,i,(mb i).2 ha,
          r.inj (by simpa only [inv_sr,sr_mul_sr] using hab)⟩

end Dihedral014
