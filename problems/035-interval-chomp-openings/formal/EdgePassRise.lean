import EdgePassAlign
namespace EdgePass
open Interval Rim
noncomputable section
variable {a c x y : Nat} {P : Board}

variable {i j k : Nat}

theorem subLoop (h : j≤k) (e : j%2=k%2) (b : Index a c i j) {v w : Nat}
    (m : Loop a c i k v w) : Loop a c i j v w := by
  have := b.lo; have := b.mid
  unfold Loop Main Adj at m ⊢
  rcases m with (m|m|m|m)|m
  · exact .inl (.inl m)
  · exact .inl (.inr (.inl m))
  · exact .inl (.inr (.inr (.inl (by omega))))
  · exact .inl (.inr (.inr (.inr (by omega))))
  exact .inr m

theorem rise (s : Size a c) (u : Odd a c i j P)
    (t : Adj (i+1) (a+3-2*c) x y) (p : P x)
    (b : Index a c i k) (jk : j≤k) (yk : y≤k) (eq : k=j ∨ k=y)
    (q : P (2*a+1+k-c)) : Odd a c i k (duo a c P x y) := by
  have := s.width; have := s.offset; have := s.even; have := s.odd
  have := u.idx.lo; have := u.idx.mid; have := u.idx.hi; have := u.idx.endH
  have := u.idx.oddI; have oj := u.idx.oddJ; have ok := b.oddJ; have := b.endH
  have e := t.2.1
  refine ⟨afterFrame s u (.inr t) p,b,fun h => u.miss h.1.1,fun _ g h => u.jmax _ g h.1.1,
    ?_,?_,?_,?_⟩
  · intro v g h
    have f := u.hmin _ g h.1.1
    have d := h.2
    unfold D at d; unfold Adj at t; unfold High at g; omega
  · apply (duo_eq ..).mpr; refine ⟨u.j0,?_⟩
    rw [neighboring s e]; unfold Adj at t; omega
  · apply (duo_eq ..).mpr; refine ⟨q,?_⟩
    rw [neighboring s e]; unfold Adj at t; omega
  intro v w m
  have v' := u.keep v w (subLoop jk (by omega) u.idx m)
  rw [duo_eq,duo_eq,v',neighboring s e,neighboring s e]
  apply and_congr_right; intro _
  unfold Loop Main Adj at m; unfold Adj at t
  rcases m with (m|m|m|m)|m <;> omega

theorem suffix (s : Size a c) (u : Odd a c i j P) (k : low a c x) (l : j<x)
    (v : x%2=0 ∨ ¬P (2*a+1+x-c)) : hCount a c (cut a c P x)%2=0 := by
  obtain ⟨_,_,_,_⟩ := s
  obtain ⟨_,_,_,_,_,_⟩ := u.idx
  unfold low at k
  by_cases w : 2*c≤x
  · have h : hCount a c (cut a c P x)=0 := by
      apply pop0; intro y b d p; exact p.2 (by unfold D; omega)
    rw [h]
  have ind : ∃ r, (r=x ∨ r=x+1 ∧ ¬P (2*a+1+x-c)) ∧ r%2=0 := by
    by_cases e : x%2=0
    · exact ⟨x,.inl rfl,e⟩
    exact ⟨x+1,.inr ⟨rfl,v.resolve_left e⟩,by omega⟩
  obtain ⟨r,g,d⟩ := ind
  have e : hCount a c (cut a c P x)=pop P (2*a+1+r-c) (2*a+c+1) := by
    unfold hCount
    rw [popAdd _ (show 2*a+3≤2*a+1+r-c by omega) (show 2*a+1+r-c≤2*a+c+1 by omega),
      pop0 (by
        intro y a' b p
        have m := p.2; unfold D at m
        rcases g with t|⟨t,z⟩
        · omega
        exact z (by rw [← show y=2*a+1+x-c by omega]; exact p.1)),Nat.zero_add]
    apply popEq; intro y a' b; exact ⟨fun h => h.1,fun h => ⟨h,by unfold D; omega⟩⟩
  rw [e]
  apply evenBlock (by omega)
  intro v w' m
  apply u.keep
  exact .inl (.inr (.inr (.inr (by unfold Adj at m ⊢; omega))))
end
end EdgePass
