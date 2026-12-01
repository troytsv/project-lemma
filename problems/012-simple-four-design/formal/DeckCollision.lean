import PairFacts

namespace Design13.Cyclic

theorem candidate_mem {a b : Nat} (ha : a ∈ rows) (hb : b ∈ rows) (hle : a ≤ b) :
    (a,b) ∈ candidates := by
  unfold candidates
  exact List.mem_flatMap.mpr ⟨a, ha,
    List.mem_map.mpr ⟨b, List.mem_filter.mpr ⟨hb, by simpa using hle⟩, rfl⟩⟩

theorem injective_on_of_nodup {α β : Type} {f : α → β} {x y : α} {l : List α}
    (h : (l.map f).Nodup) (hx : x ∈ l) (hy : y ∈ l) (he : f x = f y) : x = y := by
  induction l with
  | nil => simp at hx
  | cons z l ih =>
    obtain ⟨hn, hp⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hx with xz | xt
    · rcases List.mem_cons.mp hy with yz | yt
      · exact xz.trans yz.symm
      · exact False.elim (hn (show f z ∈ l.map f from (xz ▸ he).symm ▸ List.mem_map_of_mem yt))
    · rcases List.mem_cons.mp hy with yz | yt
      · exact False.elim (hn (show f z ∈ l.map f from (yz ▸ he) ▸ List.mem_map_of_mem xt))
      · exact ih hp xt yt

theorem key_match {a b c d : Nat}
    (h : ∀ t ∈ triples, (cell a t + cell b t)%3 = (cell c t + cell d t)%3) :
    key (a,b) = key (c,d) := by
  unfold key
  rw [List.map_congr_left h]

theorem key_comm (a b : Nat) : key (a,b) = key (b,a) := by
  exact key_match (fun _ _ => by rw [Nat.add_comm])

theorem sorted_mem {a b : Nat} (ha : a ∈ rows) (hb : b ∈ rows) :
    (min a b, max a b) ∈ candidates := by
  by_cases h : a ≤ b
  · simpa [Nat.min_eq_left h,Nat.max_eq_right h] using candidate_mem ha hb h
  · have h' : b ≤ a := by omega
    simpa [Nat.min_eq_right h',Nat.max_eq_left h'] using candidate_mem hb ha h'

theorem key_sorted (a b : Nat) : key (min a b,max a b) = key (a,b) := by
  by_cases h : a ≤ b
  · simp [Nat.min_eq_left h,Nat.max_eq_right h]
  · have h' : b ≤ a := by omega
    simpa [Nat.min_eq_right h',Nat.max_eq_left h'] using key_comm b a

theorem overlap {a b c d : Nat} (ha : a ∈ rows) (hb : b ∈ rows)
    (hc : c ∈ rows) (hd : d ∈ rows)
    (h : ∀ t ∈ triples, (cell a t + cell b t)%3 = (cell c t + cell d t)%3) :
    a = c ∨ a = d := by
  have he : key (min a b,max a b) = key (min c d,max c d) := by
    rw [key_sorted, key_sorted]
    exact key_match h
  have hm := injective_on_of_nodup keys_nodup (sorted_mem ha hb) (sorted_mem hc hd) he
  have h1 := congrArg Prod.fst hm
  have h2 := congrArg Prod.snd hm
  change min a b = min c d at h1
  change max a b = max c d at h2
  omega
end Design13.Cyclic
