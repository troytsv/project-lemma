import CFanSlots
namespace Current.Fan
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}

/-- Points read in column s, starting the count at W_{-3}. -/
def sites (a p s x : Nat) :=
  x=a-3+s ∨ x=2*a-3+s ∨ x=p+1+s ∨ (3≤s ∧ (x=s-3 ∨ x=2*a-(p+3)+(s-3)))

structure Scan (a p i j : Nat) (l : List Tile) : Prop where
  order : List.Pairwise (connected (D a (p+4))) l
  rank : ∀ t∈l, t.d.site=true → ∃ r, Spot a p r t ∧ 5*i≤r ∧ r<5*j
  reads : ∀ s x, i≤s → s<j → sites a p s x → active l x

variable {l m : List Tile}

theorem Scan.append (lo : 4≤p) (wide : 4*p+14≤a) 
    (middle : i≤j ∧ j≤k) (r : Scan a p i j l) (v : Scan a p j k m) : Scan a p i k (l++m) := by
  constructor
  · refine List.pairwise_append.mpr ⟨r.order,v.order,?_⟩
    intro s hs t ht su tu
    obtain ⟨_,c,_,z⟩ := r.rank s hs su
    obtain ⟨_,d,b,_⟩ := v.rank t ht tu
    exact sorted lo wide c d (by omega) su tu
  · intro t e ts
    rcases List.mem_append.mp e with f | f
    · obtain ⟨n,s,h,_⟩ := r.rank t f ts
      exact ⟨n,s,h,by omega⟩
    obtain ⟨n,s,_,h⟩ := v.rank t f ts
    exact ⟨n,s,by omega,h⟩
  intro s x ls rs e
  by_cases c : s<j
  · obtain ⟨t,h,u,d⟩ := r.reads _ _ ls c e
    exact ⟨t,List.mem_append.mpr (.inl h),u,d⟩
  obtain ⟨t,h,u,d⟩ := v.reads _ _ (by omega) rs e
  exact ⟨t,List.mem_append.mpr (.inr h),u,d⟩

theorem Scan.skip (r : Scan a p i j l) :
    Scan a p i j (⟨h,branch,b⟩ :: l) := by
  constructor
  · exact List.pairwise_cons.mpr ⟨by simp [connected,branch],r.order⟩
  · intro t e ts
    rcases List.mem_cons.mp e with rfl | e
    · contradiction
    exact r.rank _ e ts
  intro s x ls rs e
  obtain ⟨t,h,u,d⟩ := r.reads _ _ ls rs e
  exact ⟨t,List.mem_cons.mpr (.inr h),u,d⟩

theorem scanNeg {b₀ b₁ b₂} (lo : 4≤p) (wide : 4*p+14≤a) (z : i<3) :
    Scan a p i (i+1) (neg a p i b₀ b₁ b₂) := by
  have q : i<p+3 := by omega
  constructor
  · simp [neg,List.pairwise_cons]
    exact ⟨⟨sorted lo wide (.W q) (.E q) (by omega),
        sorted lo wide (.W q) (.R q) (by omega)⟩, sorted lo wide (.E q) (.R q) (by omega)⟩
  · intro t h _
    simp [neg] at h
    rcases h with rfl|rfl|rfl
    · exact ⟨_,.W q,by omega,by omega⟩
    · exact ⟨_,.E q,by omega,by omega⟩
    · exact ⟨_,.R q,by omega,by omega⟩
  intro s x ls rs e
  simp [sites] at e
  simp [active,neg,tagW,tagE,tagR]; omega

theorem scanCol {b₀ b₁ b₂ b₃ b₄} (lo : 4≤p) (wide : 4*p+14≤a) (z : i<p) :
    Scan a p (i+3) (i+4) (col a p i b₀ b₁ b₂ b₃ b₄) := by
  have q : i+3<p+3 := by omega
  have w : Spot a p (1+5*(i+3)) ⟨b₁,tagW,a+i⟩ := by
    rw [show a+i=a-3+(i+3) by omega]; exact .W q
  have e : Spot a p (2+5*(i+3)) ⟨b₂,tagE,2*a+i⟩ := by
    rw [show 2*a+i=2*a-3+(i+3) by omega]; exact .E q
  have r : Spot a p (3+5*(i+3)) ⟨b₃,tagR,p+4+i⟩ := by
    rw [show p+4+i=p+1+(i+3) by omega]; exact .R q
  have f := Spot.F (a:=a) (t:=b₄) z
  have g := Spot.X (a:=a) (t:=b₀) z
  constructor
  · simp [col,List.pairwise_cons]
    exact ⟨⟨sorted lo wide g w (by omega),sorted lo wide g e (by omega),
        sorted lo wide g r (by omega),sorted lo wide g f (by omega)⟩,
      ⟨sorted lo wide w e (by omega),sorted lo wide w r (by omega),sorted lo wide w f (by omega)⟩,
      ⟨sorted lo wide e r (by omega),sorted lo wide e f (by omega)⟩,sorted lo wide r f (by omega)⟩
  · intro t h _
    simp [col] at h
    rcases h with rfl|rfl|rfl|rfl|rfl
    · exact ⟨_,g,by omega,by omega⟩
    · exact ⟨_,w,by omega,by omega⟩
    · exact ⟨_,e,by omega,by omega⟩
    · exact ⟨_,r,by omega,by omega⟩
    · exact ⟨_,f,by omega,by omega⟩
  intro s x ls rs d
  simp [sites] at d
  simp [active,col,tagX,tagW,tagE,tagR,tagF]; omega

end
end Current.Fan
