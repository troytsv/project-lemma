module

public import Lemma034.MatchCounts

@[expose] public section

namespace Chomp.Match
open Numbers Box Series Actual Garden
variable {S U V A B C D E W X M Z H : Pool} {m N x y i j k a p q t : Nat}
variable {f v : Nat → Nat} {K : Chain.Arena} {G : Chain.Net}
theorem shrink (z : maps X W G.n v) (c : numbered G.n N v) (h : k<G.n) :
    maps (gone X (v k)) (Chain.drop W k) G.n v := by
  intro p
  rw [gone,z]
  constructor
  · rintro ⟨⟨i,t,w,b⟩,f⟩
    exact ⟨i,t,⟨w,fun eq => f (b.trans (congrArg v eq))⟩,b⟩
  rintro ⟨i,t,⟨w,e⟩,b⟩
  exact ⟨⟨i,t,w,b⟩,fun q => e (c.2 i k t h (b.symm.trans q))⟩

theorem Fits.next (q : Fits S X E W N G v) (h : k<G.n) (a : W k)
    (l : num N (remove S E (v k))%2=1) :
    Fits S (gone X (v k)) (remove S E (v k)) (Chain.drop W k) N G v := by
  refine ⟨q.labels,shrink q.image q.labels h,l,?_,?_,?_⟩
  · intro i b w
    rw [turn q.odd l, q.moves _ b w.1,q.edges i k b h w.1 a w.2,G.flip b h w.2 a]
  · intro i j b c e f n
    have z : num N (countBoth S (remove S E (v k)) (v i) (v j))=
        num N (countBoth S E (v i) (v j)) := by
      apply Fan.counted
      intro t _
      exact ⟨fun r => ⟨r.1.1,r.2⟩,fun r =>
        ⟨⟨r.1,q.small i j k b c h e.1 f.1 a n e.2 f.2 t r⟩,r.2⟩⟩
    rw [z,q.edges _ _ b c e.1 f.1 n]
  intro i j s b c d e f u m n r t w
  exact q.small i j s b c d e.1 f.1 u.1 m n r t ⟨w.1.1,w.2⟩

theorem Fits.outcome (q : Fits S X E W N G v) :
    Garden.cold S N X E ↔ G.graph.cold W := by
  generalize eq : num G.n W=k
  induction k using Nat.strongRecOn generalizing X E W with
  | ind k ih =>
    have step (i : Nat) (b : i<G.n) (u : W i) (a : num N (remove S E (v i))%2=1) :
        Garden.cold S N (gone X (v i)) (remove S E (v i)) ↔ G.graph.cold (Chain.drop W i) := by
      have sm : num G.n (Chain.drop W i)<num G.n W :=
        strict_size (fun _ h => h.1) u (fun t => t.2 rfl) b
      exact ih _ (Nat.lt_of_lt_of_eq sm eq) (q.next b u a) rfl
    rw [Garden.cold_rule,G.graph.play]
    apply not_congr
    constructor
    · rintro ⟨x,_,t,h,l⟩
      obtain ⟨i,b,u,rfl⟩ := (q.image _).mp t
      exact ⟨i,b,u,(q.moves _ b u).mp h,(step i b u h).mp l⟩
    rintro ⟨i,b,u,h,l⟩
    have a := (q.moves _ b u).mpr h
    exact ⟨v i,q.labels.1 _ b,(q.image _).mpr ⟨i,b,u,rfl⟩,a,(step i b u a).mpr l⟩

end Chomp.Match
