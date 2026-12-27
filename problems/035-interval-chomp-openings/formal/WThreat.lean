import WTrace
namespace Current.Wide
def strike (f : Feed) (s : Keys) (a : List Tile) (u : Tile) (b : List Tile) :=
  run (ahead f u.d.later) b
    (hop u.t false (run (behind f u.d.prior) a (s.atTag u.d.prior)))

def threat (f : Feed) (w : List Tile) (s : Keys) :=
  ∃ a u b, w=a++u::b ∧ u.d.prior<4 ∧ u.d.site=true ∧ f u=true ∧ strike f s a u b=1

variable {p l r : Page} {w : List Tile} {u : Tile} {f : Feed}
         {e i x y z : Nat} {s : Keys}

theorem strikeStep {v : Tile} {a b : List Tile} (h : v.d.prior<4) :
    strike f s (u::a) v b=strike f (s.step u.t u.d (f u) z) a v b := by
  unfold strike
  rw [run,stepTag h]
  rfl

theorem peel (c : u.d.prior<4) :
    threat f (u::w) s ↔
      (u.d.site=true ∧ f u=true ∧ strike f s [] u w=1) ∨
      threat f w (s.step u.t u.d (f u) z) := by
  constructor
  · rintro ⟨a,v,b,h,e,k⟩
    cases a with
    | nil => cases h; exact .inl k
    | cons y a =>
      simp only [List.cons_append,List.cons.injEq] at h
      obtain ⟨rfl,h⟩ := h
      exact .inr ⟨a,v,b,h,e,k.1,k.2.1,(strikeStep e).symm ▸ k.2.2⟩
  rintro (h|⟨a,v,b,j,e,k,t,l⟩)
  · exact ⟨[],u,w,rfl,c,h⟩
  exact ⟨u::a,v,b,by simp only [List.cons_append,j],e,k,t,(strikeStep e).trans l⟩

theorem traceStep (d : Edge u.t u.d p l r) (trace : ∀ b, offered u b →
    Wired (if b then r else l) w) (h : fits f) (n : i<p.n) :
    let y := p.entry i
    ∃ v, reaches (if f u then r else l) (y.step u.t u.d (f u) v) ∧
      (run f w v=1 ↔ run f (u::w) y.bad=1 ∨
          (u.d.site=true ∧ f u=true ∧ strike f y [] u w=1)) := by
  have next := d.play i n
  dsimp only at next ⊢
  cases hu : f u with
  | false =>
    refine ⟨_,next.1,?_⟩; simp [run,hu]
  | true =>
    by_cases site : u.d.site=true
    · rw [ite_eq_left site] at next
      have wired : Wired r w := trace true (by rw [←hu]; exact h u)
      obtain ⟨k,x,j,z,m,o,v⟩ := next.2
      refine ⟨z,v,?_⟩
      rw [wired.join h o,wired.cast h m]
      simp [run,hu,site,strike]
    rw [ite_eq_right site] at next
    refine ⟨_,next.2,?_⟩; simp [run,hu,site]

theorem Wired.correct (g : Wired p w) (h : fits f) (v : reaches p s) :
    run f w s.main=1 ↔ ¬(run f w s.bad=1 ∨ threat f w s) := by
  induction g generalizing s with
  | stop z =>
    simp only [final,Bool.and_eq_true,beq_iff_eq] at z
    have k : ¬threat f [] s := by
      rintro ⟨a,t,b,e,_⟩; simp at e
    rcases v with q|⟨i,u,rfl⟩
    · simp [run,q.1,q.2]
    have b := fromEach z.2 u
    simp only [Bool.and_eq_true,beq_iff_eq] at b
    simp [run,b.1,b.2,k]
  | @more p l r u w d tr ih =>
    rcases v with q|⟨i,n,rfl⟩
    · have z := (Wired.more d tr).zeroOne h
      rw [q.1,q.2,z.1,z.2]; simp
    obtain ⟨z,hz,rwz⟩ := traceStep d tr h n
    have e := ih _ (h u) hz
    rw [show ((p.entry i).step u.t u.d (f u) z).bad=z by rfl,rwz,or_assoc] at e
    rw [peel (z:=z) d.bound]
    exact e

#print axioms Wired.correct
end Current.Wide

