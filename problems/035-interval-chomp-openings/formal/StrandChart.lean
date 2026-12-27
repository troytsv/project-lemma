import StrandPair

namespace Interval.Strand
def pos (n : Nat) (L : Nat → Nat) (u x : Nat) :=
  ∃ i, i<n ∧ u.testBit i = true ∧ L i = x

def take (d : Nat → Nat) (u i : Nat) := u ^^^ (u &&& d i)

def chart (n : Nat) (d : Nat → Nat) (flag : Nat → Bool) (V : List Nat) (u : Nat) : Bool :=
  !flag u && (List.range n).all fun i =>
    let v := take d u i
    !u.testBit i || flag v || (List.range n).any fun j =>
      v.testBit j && V.contains (take d v j)

structure Picture (a c n : Nat) (J : Mark) (L d : Nat → Nat) (flag : Nat → Bool) : Prop where
  edge : ∀ i, i<n → ∀ j, j<n → (D a c (L i) (L j) ↔ (d i).testBit j)
  exit : ∀ u, J (pos n L u) ↔ flag u

variable {a c n i u : Nat} {J : Mark} {L d : Nat → Nat} {flag : Nat → Bool} {V : List Nat}

theorem survives (u i j : Nat) (d : Nat → Nat) :
    (take d u i).testBit j ↔ u.testBit j = true ∧ ¬ (d i).testBit j := by
  rw [take, Nat.testBit_xor, Nat.testBit_and]
  cases u.testBit j <;> cases (d i).testBit j <;> decide

theorem Picture.step (p : Picture a c n J L d flag) (b : i<n) (u : Nat) :
    cut a c (pos n L u) (L i) = pos n L (take d u i) := by
  funext x; apply propext
  constructor
  · rintro ⟨⟨j,h,z,rfl⟩,e⟩
    exact ⟨j,h,(survives _ _ _ _).mpr ⟨z,fun t => e ((p.edge i b j h).mpr t)⟩,rfl⟩
  rintro ⟨j,h,z,rfl⟩
  obtain ⟨t,g⟩ := (survives _ _ _ _).mp z
  exact ⟨⟨j,h,t,rfl⟩,fun f => g ((p.edge i b j h).mp f)⟩

theorem Picture.done (p : Picture a c n J L d flag)
    (ok : V.all (chart n d flag V)) (root : u ∈ V) :
    Loss a c J (pos n L u) := by
  have b : ∃ N, ∀ w x, pos n L w x → x<N := by
    suffices h : ∃ N, ∀ j, j<n → L j<N by
      obtain ⟨N,h⟩ := h
      exact ⟨N,fun _ _ ⟨j,t,_,e⟩ => e ▸ h j t⟩
    clear p ok
    induction n with
    | zero => exact ⟨0,by omega⟩
    | succ k ih =>
      obtain ⟨N,h⟩ := ih
      exact ⟨N+L k+1,fun j t => by
        by_cases e : j=k
        · subst j; omega
        have := h j (by omega)
        omega⟩
  obtain ⟨N,b⟩ := b
  induction h : count (pos n L u) N using Nat.strongRecOn generalizing u with
  | ind k ih =>
    have g := List.all_eq_true.mp ok u root
    simp only [chart, Bool.and_eq_true, Bool.not_eq_true', List.all_eq_true, List.mem_range,
      Bool.or_eq_true, List.any_eq_true, List.contains_iff_mem] at g
    refine .all (fun f => by have := (p.exit u).mp f; simp [this] at g) ?_
    rintro x ⟨i,t,q,rfl⟩
    have e := g.2 i t
    rw [p.step t]
    rcases e with (e|f)|⟨j,v,bj,mem⟩
    · simp [q] at e
    · exact .exit ((p.exit _).mpr f)
    have p₁ : pos n L u (L i) := ⟨i,t,q,rfl⟩
    have p₂ : pos n L (take d u i) (L j) := ⟨j,v,bj,rfl⟩
    refine .pick p₂ ?_
    rw [p.step v]
    have drop : ∀ w l, l<n → pos n L w (L l) → count (pos n L (take d w l)) N < count (pos n L w) N := by
      intro w l r z
      rw [←p.step r]
      exact size_down (fun _ x => x.1) z (fun x => x.2 (.inl rfl)) N (b _ _ z)
    exact ih _ (Nat.lt_trans (drop _ _ v p₂) (h ▸ drop _ _ t p₁)) mem rfl

#print axioms Picture.done
end Interval.Strand
