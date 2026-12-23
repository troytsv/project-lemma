module

public import Lemma031.Choose78

@[expose] public section

open Finset
namespace Stars15.Frame78
variable (z : Frame78)

theorem getFull {a b c d e : Edge} (enum : z.G = {a,b,c,d,e}) :
    Full (fun t => t = 78) (z.w a) (z.w b) (z.w c) (z.w d) (z.w e) := by
  obtain ⟨x,hx,_,paid⟩ := z.clear ∅ (by simpa [uses] using z.tips)
  rcases z.three_pick enum hx (fun t => t = 78) paid with
    ⟨ha,hb,hc,v⟩ | ⟨ha,hb,hd,v⟩ | ⟨ha,hb,he,v⟩ | ⟨ha,hc,hd,v⟩ | ⟨ha,hc,he,v⟩ | ⟨ha,hd,he,v⟩ | ⟨hb,hc,hd,v⟩ | ⟨hb,hc,he,v⟩ | ⟨hb,hd,he,v⟩ | ⟨hc,hd,he,v⟩
  · exact Or.inl v
  · exact Or.inr (Or.inl v)
  · exact Or.inr (Or.inr (Or.inl v))
  · exact Or.inr (Or.inr (Or.inr (Or.inl v)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl v))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl v)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl v))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl v)))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl v))))))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (v)))))))))

theorem getSkipCE {a b c d e : Edge} (enum : z.G = {a,b,c,d,e})
    (ce : c ≠ e) (ce0 : extra c e = 0) (few : z.uses ≤ 1) :
    SkipCE (fun t => t = 78) (z.w a) (z.w b) (z.w c) (z.w d) (z.w e) := by
  obtain ⟨x,hx,off,paid⟩ := z.clear (c ∩ e) (Nat.add_le_add (pair_small ce ce0) few)
  rcases z.three_pick enum hx (fun t => t = 78) paid with
    ⟨ha,hb,hc,v⟩ | ⟨ha,hb,hd,v⟩ | ⟨ha,hb,he,v⟩ | ⟨ha,hc,hd,v⟩ | ⟨ha,hc,he,v⟩ | ⟨ha,hd,he,v⟩ | ⟨hb,hc,hd,v⟩ | ⟨hb,hc,he,v⟩ | ⟨hb,hd,he,v⟩ | ⟨hc,hd,he,v⟩
  · exact Or.inl v
  · exact Or.inr (Or.inl v)
  · exact Or.inr (Or.inr (Or.inl v))
  · exact Or.inr (Or.inr (Or.inr (Or.inl v)))
  · exact False.elim (off (mem_inter.mpr ⟨hc,he⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl v))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl v)))))
  · exact False.elim (off (mem_inter.mpr ⟨hc,he⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (v))))))
  · exact False.elim (off (mem_inter.mpr ⟨hc,he⟩))

theorem getSkipDE {a b c d e : Edge} (enum : z.G = {a,b,c,d,e})
    (de : d ≠ e) (de0 : extra d e = 0) (few : z.uses ≤ 1) :
    SkipDE (fun t => t = 78) (z.w a) (z.w b) (z.w c) (z.w d) (z.w e) := by
  obtain ⟨x,hx,off,paid⟩ := z.clear (d ∩ e) (Nat.add_le_add (pair_small de de0) few)
  rcases z.three_pick enum hx (fun t => t = 78) paid with
    ⟨ha,hb,hc,v⟩ | ⟨ha,hb,hd,v⟩ | ⟨ha,hb,he,v⟩ | ⟨ha,hc,hd,v⟩ | ⟨ha,hc,he,v⟩ | ⟨ha,hd,he,v⟩ | ⟨hb,hc,hd,v⟩ | ⟨hb,hc,he,v⟩ | ⟨hb,hd,he,v⟩ | ⟨hc,hd,he,v⟩
  · exact Or.inl v
  · exact Or.inr (Or.inl v)
  · exact Or.inr (Or.inr (Or.inl v))
  · exact Or.inr (Or.inr (Or.inr (Or.inl v)))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl v))))
  · exact False.elim (off (mem_inter.mpr ⟨hd,he⟩))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl v)))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr (v))))))
  · exact False.elim (off (mem_inter.mpr ⟨hd,he⟩))
  · exact False.elim (off (mem_inter.mpr ⟨hd,he⟩))

theorem getOffTwo {a b c d e : Edge} (enum : z.G = {a,b,c,d,e})
    (ae : a ≠ e) (ae0 : extra a e = 0)
    (be : b ≠ e) (be0 : extra b e = 0) (few : z.uses ≤ 1) :
    OffTwo (fun t => t = 78 ∨ t + z.payment = 78) (z.w a) (z.w b) (z.w c) (z.w d) (z.w e) := by
  obtain ⟨x,hx,off⟩ := z.away ((a ∩ e) ∪ (b ∩ e)) (two_small ae be ae0 be0)
  have paid := z.single_fee hx few
  rcases z.three_pick enum hx (fun t => t = 78 ∨ t + z.payment = 78) paid with
    ⟨ha,hb,hc,v⟩ | ⟨ha,hb,hd,v⟩ | ⟨ha,hb,he,v⟩ | ⟨ha,hc,hd,v⟩ | ⟨ha,hc,he,v⟩ | ⟨ha,hd,he,v⟩ | ⟨hb,hc,hd,v⟩ | ⟨hb,hc,he,v⟩ | ⟨hb,hd,he,v⟩ | ⟨hc,hd,he,v⟩
  · exact Or.inl v
  · exact Or.inr (Or.inl v)
  · exact False.elim (off (mem_union.mpr (Or.inl (mem_inter.mpr ⟨ha,he⟩))))
  · exact Or.inr (Or.inr (Or.inl v))
  · exact False.elim (off (mem_union.mpr (Or.inl (mem_inter.mpr ⟨ha,he⟩))))
  · exact False.elim (off (mem_union.mpr (Or.inl (mem_inter.mpr ⟨ha,he⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inl v)))
  · exact False.elim (off (mem_union.mpr (Or.inr (mem_inter.mpr ⟨hb,he⟩))))
  · exact False.elim (off (mem_union.mpr (Or.inr (mem_inter.mpr ⟨hb,he⟩))))
  · exact Or.inr (Or.inr (Or.inr (Or.inr (v))))

theorem getLeftPath {a b c d e : Edge} (enum : z.G = {a,b,c,d,e})
    (ae : a ≠ e) (ae0 : extra a e = 0)
    (cd : c ≠ d) (cd0 : extra c d = 0) :
    LeftPath (fun t => t ≤ 78 ∧ 78 ≤ t + z.payment) (z.w a) (z.w b) (z.w c) (z.w d) (z.w e) := by
  obtain ⟨x,hx,off⟩ := z.away ((a ∩ e) ∪ (c ∩ d)) (two_small ae cd ae0 cd0)
  have paid := z.fee_range hx
  rcases z.three_pick enum hx (fun t => t ≤ 78 ∧ 78 ≤ t + z.payment) paid with
    ⟨ha,hb,hc,v⟩ | ⟨ha,hb,hd,v⟩ | ⟨ha,hb,he,v⟩ | ⟨ha,hc,hd,v⟩ | ⟨ha,hc,he,v⟩ | ⟨ha,hd,he,v⟩ | ⟨hb,hc,hd,v⟩ | ⟨hb,hc,he,v⟩ | ⟨hb,hd,he,v⟩ | ⟨hc,hd,he,v⟩
  · exact Or.inl v
  · exact Or.inr (Or.inl v)
  · exact False.elim (off (mem_union.mpr (Or.inl (mem_inter.mpr ⟨ha,he⟩))))
  · exact False.elim (off (mem_union.mpr (Or.inr (mem_inter.mpr ⟨hc,hd⟩))))
  · exact False.elim (off (mem_union.mpr (Or.inl (mem_inter.mpr ⟨ha,he⟩))))
  · exact False.elim (off (mem_union.mpr (Or.inl (mem_inter.mpr ⟨ha,he⟩))))
  · exact False.elim (off (mem_union.mpr (Or.inr (mem_inter.mpr ⟨hc,hd⟩))))
  · exact Or.inr (Or.inr (Or.inl v))
  · exact Or.inr (Or.inr (Or.inr (v)))
  · exact False.elim (off (mem_union.mpr (Or.inr (mem_inter.mpr ⟨hc,hd⟩))))

theorem getRightPath {a b c d e : Edge} (enum : z.G = {a,b,c,d,e})
    (be : b ≠ e) (be0 : extra b e = 0)
    (cd : c ≠ d) (cd0 : extra c d = 0) :
    RightPath (fun t => t ≤ 78 ∧ 78 ≤ t + z.payment) (z.w a) (z.w b) (z.w c) (z.w d) (z.w e) := by
  obtain ⟨x,hx,off⟩ := z.away ((b ∩ e) ∪ (c ∩ d)) (two_small be cd be0 cd0)
  have paid := z.fee_range hx
  rcases z.three_pick enum hx (fun t => t ≤ 78 ∧ 78 ≤ t + z.payment) paid with
    ⟨ha,hb,hc,v⟩ | ⟨ha,hb,hd,v⟩ | ⟨ha,hb,he,v⟩ | ⟨ha,hc,hd,v⟩ | ⟨ha,hc,he,v⟩ | ⟨ha,hd,he,v⟩ | ⟨hb,hc,hd,v⟩ | ⟨hb,hc,he,v⟩ | ⟨hb,hd,he,v⟩ | ⟨hc,hd,he,v⟩
  · exact Or.inl v
  · exact Or.inr (Or.inl v)
  · exact False.elim (off (mem_union.mpr (Or.inl (mem_inter.mpr ⟨hb,he⟩))))
  · exact False.elim (off (mem_union.mpr (Or.inr (mem_inter.mpr ⟨hc,hd⟩))))
  · exact Or.inr (Or.inr (Or.inl v))
  · exact Or.inr (Or.inr (Or.inr (v)))
  · exact False.elim (off (mem_union.mpr (Or.inr (mem_inter.mpr ⟨hc,hd⟩))))
  · exact False.elim (off (mem_union.mpr (Or.inl (mem_inter.mpr ⟨hb,he⟩))))
  · exact False.elim (off (mem_union.mpr (Or.inl (mem_inter.mpr ⟨hb,he⟩))))
  · exact False.elim (off (mem_union.mpr (Or.inr (mem_inter.mpr ⟨hc,hd⟩))))

end Stars15.Frame78
