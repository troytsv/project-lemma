module

public import Lemma034.OffsetRows

@[expose] public section

namespace Chomp.Band
open Numbers Series Fan Exchange Box Spikes Actual Fence
variable {S U V R A B C D E W X M Z : Pool} {m d h N x y i j k a b p q r t z : Nat}
variable {P Y : Bool → Pool} {l : List Nat} {f v : Nat → Nat} {K : Chain.Arena}

namespace Base
variable (w : Base S R m d h)
include w

theorem spread (u : Plan R d h P Y) (r : RobustRows R d h P) :
    Spread S m (endAt m d h) (targetCount S m (endAt m d h)) (panes m P) := by
  intro i t l v z b
  obtain ⟨x,a,rfl⟩ := w.cut.mp t
  obtain ⟨n,s,g,k,j,q⟩ := r x a _ (w.sublist v) (by simpa only
    [offsets,List.length_map] using z) b
  refine ⟨n,fun j => m+s j,fun j => m+g j,by rwa [w.total],?_,?_⟩
  · intro i y
    obtain ⟨c,e,m1,f,e',m2,diff⟩ := j i y
    dsimp only
    refine ⟨⟨_,c,rfl⟩,by omega,avoid m1,⟨_,f,rfl⟩,by omega,avoid m2,?_⟩
    have := w.splitRest a v (u.labels _ _ c)
    have := w.splitRest a v (u.labels _ _ f)
    omega
  intro i y c
  obtain ⟨e,t,rfl⟩ := w.spills.mp c
  rw [w.splitPairs t (fun i l => u.labels _ _ (j i l).1)
    (fun i l => u.labels _ _ (j i l).2.2.2.1)]
  exact q e (by unfold endAt at y; omega) t

theorem certified (u : Plan R d h P Y) (r : RobustRows R d h P)
    (o : num d (target R)%2=1) :
    Net S m (endAt m d h) (panes m P) (panes (2*m) Y) :=
  ⟨w.panels u,by have := w.count; have := w.me; omega,
    robust (w.spread u r),fun _ a b => w.resolve u a b⟩
end Base
end Chomp.Band
