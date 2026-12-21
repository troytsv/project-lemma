import CapSound

namespace Route38
open Route7 Edge38 Finset Seven Reflection019

private theorem lower (xs : List ℤ) (m : ℤ) :
    xs.foldl min m ≤ m ∧ ∀ x ∈ xs, xs.foldl min m ≤ x := by
  induction xs generalizing m with
  | nil => simp
  | cons a xs ih =>
    have ⟨u,v⟩ := ih (min m a)
    simp only [List.foldl_cons,List.mem_cons]
    exact ⟨le_trans u (min_le_left _ _),fun x hx => hx.elim
      (fun e => (le_trans u (min_le_right _ _)).trans e.ge) (v x)⟩


private theorem trace_eq (T : Chart) (r : V) :
    let z := (T.map (detEval r)).foldl min 0
    ZoneSeven.pts (trace T r) = T.toFinset.image (fun x => detEval r x - z) := by
  intro z
  ext i
  have le (x : V) (hx : x ∈ T) : z ≤ detEval r x :=
    (lower (T.map (detEval r)) 0).2 _ (List.mem_map_of_mem (f:=detEval r) hx)
  simp only [ZoneSeven.mem_pts,trace,List.mem_map,mem_image,List.mem_toFinset]
  constructor
  · rintro ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,rfl⟩
    exact ⟨_,hx,(Int.toNat_of_nonneg (sub_nonneg.mpr (le x hx))).symm⟩
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,⟨_,⟨x,hx,rfl⟩,rfl⟩,Int.toNat_of_nonneg (sub_nonneg.mpr (le x hx))⟩

theorem trace_correct {T : Chart} {t : ℤ} {p r : V}
    (bad : Threat (labels T t p)) (flat : ∀ x ∈ T, x.2.2 = (0,0))
    (zero : dot p r = 0) (ne : r ≠ O) (pass : line T r = true) (len : T.length = 7) :
    False := by
  simp only [line,Bool.or_eq_true,Bool.and_eq_true,beq_iff_eq,bne_iff_ne] at pass
  obtain ⟨⟨flatR,axis⟩,leaf⟩ := pass.resolve_left ne
  have relation : p.1*r.1+p.2.1*r.2.1=0 := by simpa [dot,flatR] using zero
  have axes : p.1 ≠ 0 ∨ p.2.1 ≠ 0 := by
    by_contra! h
    have bound : labels T t p ⊆ {t} := by
      intro x hx
      obtain ⟨y,hy,rfl⟩ := recover hx
      simp [ev,dot,h.1,h.2,flat y hy]
    have := card_le_card bound
    rw [bad.n,card_singleton] at this
    omega
  have sc : ∃ a b : ℤ, a≠0 ∧ b≠0 ∧ a*p.1=b*r.2.1 ∧ a*p.2.1= -b*r.1 := by
    by_cases h : r.2.1=0
    · have i := axis.resolve_right (not_ne_iff.mpr h)
      rw [h,mul_zero,add_zero] at relation
      have j := (mul_eq_zero.mp relation).resolve_right i
      refine ⟨-r.1,p.2.1,neg_ne_zero.mpr i,axes.resolve_left (not_ne_iff.mpr j),by rw [j,h,mul_zero,mul_zero],?_⟩
      ring
    · have g : p.1 ≠ 0 := by
        intro g
        rw [g,zero_mul,zero_add] at relation
        exact (axes.resolve_left (not_ne_iff.mpr g)) ((mul_eq_zero.mp relation).resolve_right h)
      exact ⟨r.2.1,p.1,h,g,mul_comm _ _,by linear_combination relation⟩
  obtain ⟨a,b,ha,hb,e1,e2⟩ := sc
  let z := (T.map (detEval r)).foldl min 0
  have eq : (labels T t p).image (affine 0 a) =
      (ZoneSeven.pts (trace T r)).image (affine (a*t+b*z) b) := by
    rw [labels_eq,trace_eq,image_image,image_image]
    apply image_congr
    intro x hx
    change 0 + a * ev t p x = a*t+b*z + b*(detEval r x - z)
    simp only [ev,detEval,dot,flat x (List.mem_toFinset.mp hx),mul_zero,add_zero,zero_add]
    linear_combination x.1 * e1 + x.2.1 * e2
  have hh := bad.scale 0 ha
  rw [eq] at hh
  exact CapGrid.keep_sound (by simpa only [trace,List.length_map] using len) leaf (hh.pull hb)

theorem endLines {L : List (Region × Rule)} (ok : L.all endCheck = true) :
    proven (L.map Prod.fst) := by
  intro D h
  obtain ⟨⟨S,r⟩,hb,rfl⟩ := List.mem_map.mp h
  have pass := List.all_eq_true.mp ok _ hb
  simp only [endCheck,Bool.and_eq_true,beq_iff_eq,List.all_eq_true] at pass
  obtain ⟨⟨⟨len,ch⟩,flat⟩,proof⟩ := pass
  intro t p bad need
  obtain ⟨row,mem,nz,eq⟩ := force len bad need r ch
  exact trace_correct bad flat eq nz (proof row mem) len

end Route38
