import MiddlePassIndexRidge
namespace MiddlePass.Table
open Interval Rim Band Index
noncomputable section
variable {a c x y i j l r z : Nat} {P Q : Board} {n : Name}
set_option maxHeartbeats 1300000
open Name


theorem State.zMatch (s : Size a c) (pr : Anchor.Pen.Law a c) (v : State a c n P)
    (r : Wide a c i) (h : i≤a-6) (g : i≤k a c) (d : (flags n).z) (q : n≠n49) :
    pair a c P (2*a+i) (3*a-3) := by
  cases n <;> try contradiction
  all_goals first
    | exact v.opening s r .z 0 rfl rfl (.inl rfl) (plain s pr h)
    | exact v.opening s r .z 18 rfl rfl (.inr ⟨g,.inl (by decide)⟩) (viaY s pr h)
    | exact v.opening s r .z 20 rfl rfl (.inr ⟨g,.inl (by decide)⟩) (viaX s pr h)

theorem State.pMatch (s : Size a c) (pr : Anchor.Pen.Law a c) (sh : Short a c)
    (v : State a c n P) (r : Wide a c i) (h : i≤a-6)
    (g : k a c<i ∨ (flags n).z=false) (d : (flags n).p) (q : n≠n49) :
    pair a c P (2*a+i) (3*a+(c-2)) := by
  have m := r.2.2
  have l := r.1
  cases n <;> try contradiction
  all_goals first
    | exact v.opening s r .p 0 rfl rfl (.inl rfl) (plain s pr h)
    | exact v.opening s r .p 6 rfl rfl (.inl rfl) (sh.yx _ l h m)
    | exact v.opening s r .p 12 rfl rfl (.inl rfl) (sh.xo _ l h m)
    | skip
  all_goals have e := g.resolve_right (by decide)
  all_goals first
    | exact v.opening s r .p 3 rfl rfl (.inl rfl) (sh.zy _ e h m)
    | exact v.opening s r .p 5 rfl rfl (.inl rfl) (sh.zx _ e h m)

theorem State.zero (s : Size a c) (cover : CoverLaw a c)
    (v : State a c n P) (d : n=n1 ∨ n=n49) (r : Wide a c i) (j : k a c<i) :
    pair a c P (2*a+i) (2*a+1) := by
  rcases d with rfl|rfl <;> exact v.gate.canPair s cover r j v.stamp rfl rfl rfl rfl

theorem State.cap (s : Size a c) (pr : Anchor.Pen.Law a c) (peak : Peak a c)
    (cover : CoverLaw a c) (v : State a c n P) :
    goodAt a c off P (3*a-4) ↔ side n (tail a P) := by
  have := s.width;have := s.offset
  by_cases d : n=n1 ∨ n=n49
  · have w := v.zero s cover d (Index.high s) (by unfold k;omega)
    rw [show 2*a+(a-4)=3*a-4 by omega] at w
    exact iff_of_false (refute w.1) (fun g=>d.elim g.1 g.2.1)
  have r := not_or.mp d
  apply v.apex s r.1 r.2
  cases n <;> try contradiction
  all_goals first
    | exact peak16 s pr peak
    | exact peakZY s pr peak cover
    | exact peakZX s pr peak cover
    | exact peak22 s pr peak
    | exact peak28 s peak

end
end MiddlePass.Table
