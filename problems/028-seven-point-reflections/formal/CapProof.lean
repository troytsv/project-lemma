import EdgeBase

/-! Reuse the original support, primitive slope reduction and mask decoding.
Here we need only the exact score 38 and a real erasure to 30. -/
namespace CapGrid
open Edge38 ZoneSeven Seven Finset Reflection019 Packed019

private theorem upper (xs : List ℕ) (m : ℕ) :
    m ≤ xs.foldl max m ∧ ∀ x ∈ xs, x ≤ xs.foldl max m := by
  induction xs generalizing m with
  | nil => simp
  | cons a xs ih =>
    have ⟨u,v⟩ := ih (max m a)
    simp only [List.foldl_cons,List.mem_cons]
    exact ⟨le_trans (le_max_left _ _) u,fun x hx => hx.elim
      (fun e => e.le.trans ((le_max_right _ _).trans u)) (v x)⟩


private theorem erase_pts {xs : List ℕ} (hlen : xs.length = 7) (hc : (pts xs).card = 7)
    {z : ℕ} (hz : z ∈ xs) : pts (xs.erase z) = (pts xs).erase (z : ℤ) := by
  have hu : pts xs = insert (z : ℤ) (pts (xs.erase z)) := by
    ext w
    rw [mem_insert,mem_pts,mem_pts]
    constructor
    · rintro ⟨n,hn,rfl⟩
      by_cases he : n=z
      · exact Or.inl (congrArg _ he)
      · exact Or.inr ⟨n,(List.mem_erase_of_ne he).mpr hn,rfl⟩
    · rintro (rfl|⟨n,hn,rfl⟩)
      · exact ⟨z,hz,rfl⟩
      · exact ⟨n,List.mem_of_mem_erase hn,rfl⟩
  have hab : (z : ℤ) ∉ pts (xs.erase z) := by
    intro hz'
    have hle : (pts (xs.erase z)).card ≤ (xs.erase z).length :=
      card_image_le.trans (List.toFinset_card_le _)
    rw [List.length_erase_of_mem hz] at hle
    rw [hu,insert_eq_of_mem hz'] at hc
    omega
  rw [hu,erase_insert hab]


theorem keep_sound {xs : List ℕ} (hlen : xs.length = 7) (pass : keep xs = true) :
    ¬ Threat (pts xs) := by
  intro h
  have bound := (upper xs 0).2
  have cnt := correct bound h.n.le
  have nod : mask xs % 63 = 7 := by rw [mask_pack,pack_mod,← card_pts,h.n]
  simp only [keep,cnt,h.hit,nod,noProg bound h.ap,bne_self_eq_false,Bool.false_or] at pass
  obtain ⟨i,hi,le⟩ := List.any_eq_true.mp pass
  have eq := erase_pts hlen h.n hi
  have small : (pts (xs.erase i)).card ≤ 7 := by
    rw [eq]
    exact (card_le_card (erase_subset _ _)).trans h.n.le
  rw [correct (fun _ hj => bound _ (List.mem_of_mem_erase hj)) small,eq] at le
  have := h.hold i (mem_pts.mpr ⟨i,hi,rfl⟩)
  exact (by omega : ¬Seven.score ((pts xs).erase (i:ℤ)) ≤ 30) (of_decide_eq_true le)

theorem axes {B : Plane} {a b t : ℤ} (bad : Threat (support B t a b)) : a ≠ 0 ∨ b ≠ 0 := by
  by_contra! h
  obtain ⟨rfl,rfl⟩ := h
  have le : (support B t 0 0).card ≤ ({t} : Finset ℤ).card := by
    apply card_le_card
    intro x hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp hx
    simp [value]
  rw [bad.n,card_singleton] at le
  omega

/-- A low-score specialization collapses two different vector outputs. Taking
the perpendicular to their difference gives a bounded direction. -/
theorem ray {B : Plane} {w h : ℕ} {a b t : ℤ}
    (box : ∀ i ∈ B, i.1 ≤ w ∧ i.2 ≤ h)
    (many : 38 < distinctCount (cutOutputs B)) (bad : Threat (support B t a b)) :
    ∃ r s : ℤ, (r ≠ 0 ∨ s ≠ 0) ∧ r.natAbs ≤ 3*h ∧ s.natAbs ≤ 3*w ∧ r*b=s*a := by
  let F := fun v : ℤ × ℤ => t+a*v.1+b*v.2
  let U := (cutOutputs B).toFinset
  let R := reflections (support B t a b)
  have hh : R.card < U.card := bad.hit.le.trans_lt (by rwa [distinct_correct] at many)
  have mv (x : ℕ × ℕ) (hx : x ∈ B) : value t a b x ∈ support B t a b :=
    mem_image_of_mem _ (List.mem_toFinset.mpr hx)
  have info (z : ℤ × ℤ) (hz : z ∈ U) :
      F z ∈ R ∧ -(w:ℤ) ≤ z.1 ∧ z.1 ≤ 2*w ∧ -(h:ℤ) ≤ z.2 ∧ z.2 ≤ 2*h := by
    obtain ⟨x,hx,hys⟩ := List.mem_flatMap.mp (List.mem_toFinset.mp hz)
    obtain ⟨y,hy,rfl⟩ := List.mem_map.mp hys
    refine ⟨mem_reflections.mpr ⟨_,mv x hx,_,mv y hy,?_⟩,?_⟩
    · simp only [F,value]; ring
    · obtain ⟨_,_⟩ := box _ hx
      obtain ⟨_,_⟩ := box _ hy
      dsimp
      omega
  have maps : Set.MapsTo F U R := fun z hz => (info _ hz).1
  obtain ⟨x,hx,y,hy,ne,he⟩ := exists_ne_map_eq_of_card_lt_of_maps_to hh maps
  have ex := (info _ hx).2
  have ey := (info _ hy).2
  refine ⟨x.2-y.2,y.1-x.1,?_,by omega,by omega,?_⟩
  · by_contra! eq
    exact ne (Prod.ext (by omega) (by omega))
  · dsimp [F] at he
    linear_combination he


private theorem switch {B : Plane} {t a b x y : ℤ}
    (bad : Threat (support B t a b)) (ne : x ≠ 0 ∨ y ≠ 0) (par : x*b = y*a)
    (c : ℤ) : Threat (support B c x y) := by
  have scales : ∃ p q : ℤ, p ≠ 0 ∧ q ≠ 0 ∧ p*a=q*x ∧ p*b=q*y := by
    by_cases hx : x=0
    · have hy := ne.resolve_left (not_ne_iff.mpr hx)
      have ha : a = 0 := (mul_eq_zero.mp (by rw [← par,hx,zero_mul] : y*a=0)).resolve_left hy
      have hb := (axes bad).resolve_left (not_ne_iff.mpr ha)
      exact ⟨y,b,hy,hb,by rw [ha,hx,mul_zero,mul_zero],mul_comm _ _⟩
    · have ha : a ≠ 0 := by
        intro ha
        have h : b=0 := (mul_eq_zero.mp (by rw [par,ha,mul_zero] : x*b=0)).resolve_left hx
        exact ((axes bad).resolve_left (not_ne_iff.mpr ha)) h
      exact ⟨x,a,hx,ha,mul_comm _ _,by rw [par,mul_comm]⟩
  obtain ⟨p,q,hp,hq,ha,hb⟩ := scales
  have eq : (support B t a b).image (affine (q*c) p) =
      (support B c x y).image (affine (p*t) q) := by
    rw [support,support,image_image,image_image]
    apply image_congr
    intro u _
    simp only [Function.comp_apply,affine,value]
    linear_combination u.1 * ha + u.2 * hb
  have bh := bad.scale (q*c) hp
  rw [eq] at bh
  exact bh.pull hq

private theorem same_sign (B : Plane) (i j : ℕ) :
    support B 0 i j = pts (labels B i j) := by
  ext z
  simp only [support,mem_image,List.mem_toFinset,mem_pts,labels,List.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    exact ⟨_,⟨x,hx,rfl⟩,by simp [value]⟩
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    exact ⟨x,hx,by simp [value]⟩

private theorem opposite_sign (B : Plane) (i j : ℕ) (hgt : ℕ) (h : ∀ x ∈ B, x.2 ≤ hgt) :
    support B ((hgt:ℤ)*j) i (-(j:ℤ)) = pts (B.map fun p => i*p.1+j*(hgt-p.2)) := by
  ext z
  simp only [support,mem_image,List.mem_toFinset,mem_pts,List.mem_map]
  constructor
  · rintro ⟨x,hx,rfl⟩
    refine ⟨_,⟨x,hx,rfl⟩,?_⟩
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (h _ hx),value]
    norm_num
    ring
  · rintro ⟨_,⟨x,hx,rfl⟩,rfl⟩
    refine ⟨x,hx,?_⟩
    simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_sub (h _ hx),value]
    norm_num
    ring

/-- No horizontal, vertical, or negatively oriented direction is omitted. -/
theorem sound (B : Plane) (w h : ℕ) (pass : check (B,w,h) = true)
    (t a b : ℤ) : ¬Threat (support B t a b) := by
  intro bad
  simp only [check,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq,List.all_eq_true,
    List.mem_range] at pass
  obtain ⟨⟨⟨len,hb⟩,many⟩,checks⟩ := pass
  obtain ⟨r,s,ne,hr,hs,par⟩ := ray hb many bad
  obtain ⟨i,j,hi,hj,cop,direction⟩ := signed ne par
  have nonzero : (i:ℤ) ≠ 0 ∨ (j:ℤ) ≠ 0 := by
    by_contra! hz
    rw [show i = 0 by omega, show j = 0 by omega] at cop
    exact (by decide : Nat.gcd 0 0 ≠ 1) cop
  have pass := checks i (by omega) j (by omega)
  simp only [CapGrid.direction,cop,bne_self_eq_false,Bool.false_eq_true,ite_false,Bool.and_eq_true,Bool.or_eq_true,
    beq_iff_eq] at pass
  rcases direction with d|⟨ni,nj,d⟩
  · have hyp := switch bad nonzero d 0
    rw [same_sign] at hyp
    exact keep_sound (by simpa only [labels,List.length_map] using len) pass.1 hyp
  · have hyp := switch bad (y:=-(j:ℤ)) (Or.inl (by omega)) d ((h:ℤ)*j)
    rw [opposite_sign _ _ _ h (fun x hx => (hb x hx).2)] at hyp
    exact keep_sound (by simpa only [List.length_map] using len) (pass.2.resolve_left
      (not_or.mpr ⟨ni,nj⟩)) hyp

end CapGrid
