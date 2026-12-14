module

public import WindowFlip
public import Realize
public import Physical

@[expose] public section


namespace Splice.Windows

private theorem raw_step {n : Nat} {x y : Fin 7 × Fin n}
    (h : step (x.1.val,x.2.val) (y.1.val,y.2.val) = true) : Physical.step x y := by
  apply (Physical.sameStep _ _).mp
  simp only [step,decide_eq_true_eq] at h
  let dist := fun (a b : Nat) => max a b - min a b
  change (dist x.1.val y.1.val = 2 ∧ dist x.2.val y.2.val = 3) ∨
         (dist x.1.val y.1.val = 3 ∧ dist x.2.val y.2.val = 2)
  unfold dist
  omega

theorem realize {n m d w : Nat} {a : P} {xs : List P} (h : Layout n w d a xs)
    (len : (a :: xs).length = m) (hm : 0 < m) :
    ∃ (f : Flags w → Fin m → Fin 7 × Fin n) (x y : Fin 7 × Fin n),
      (∀ s, Physical.valid (f s) ∧ f s ⟨0,hm⟩ = x ∧ f s ⟨m-1,by omega⟩ = y) ∧
      Function.Injective (fun s => Set.range (f s)) := by
  subst m
  obtain ⟨fit,_,_,out,ch,b,five⟩ := h
  obtain ⟨bound,nd,leg,_⟩ := fit
  let p := a :: xs
  let raw := fun i : Fin p.length => p.get i
  let unpack := fun u : Fin 7 × Fin n => (u.1.val,u.2.val)
  let f : Flags w → Fin p.length → Fin 7 × Fin n := fun s i =>
    let hb := bounds (d:=d) s (bound _ (List.get_mem p i))
    (⟨(changeAt d s (raw i)).1,hb.1⟩,⟨(changeAt d s (raw i)).2,hb.2⟩)
  have view (s : Flags w) (i : Fin p.length) : unpack (f s i) = changeAt d s (raw i) := rfl
  have undo (s : Flags w) (i : Fin p.length) : original d w (unpack (f s i)) = raw i :=
    decode s (five _ (List.get_mem p i))
  have same (s t : Flags w) (i j : Fin p.length) (e : f s i = f t j) : i = j := by
    apply List.nodup_iff_injective_get.mp nd
    exact (undo s i).symm.trans ((congrArg (fun z => original d w (unpack z)) e).trans (undo t j))
  have fixed (s t : Flags w) (i : Fin p.length) (ho : ¬ inside d w (raw i).2) :
      f s i = f t i := by
    have eq : unpack (f s i) = unpack (f t i) := by rw [view,view]; simp [changeAt,ho]
    exact Prod.ext (Fin.ext (congrArg Prod.fst eq)) (Fin.ext (congrArg Prod.snd eq))
  let first : Fin p.length := ⟨0,hm⟩
  let last : Fin p.length := ⟨p.length-1,by change 0 < p.length at hm; omega⟩
  let off : Flags w := fun _ => false
  refine ⟨f,f off first,f off last,?_,?_⟩
  · intro s
    have last_safe : ¬inside d w (raw last).2 := by
      apply last_out ch last.val last.isLt
      change p.length - 1 + 1 = p.length
      change 0 < p.length at hm
      omega
    refine ⟨⟨fun i j e => same s s i j e,?_⟩,fixed s off first out,fixed s off last last_safe⟩
    rintro ⟨i,hi⟩ ⟨j,hj⟩ e
    change i+1 = j at e
    subst j
    apply raw_step
    exact keeps_step s (adjacent ch i hj) (legal_at leg i hj)
  · intro s t e
    change Set.range (f s) = Set.range (f t) at e
    funext j
    obtain ⟨i,hi⟩ := List.mem_iff_get.mp (b (d+j.val) (by unfold inside; omega))
    change raw i = (1,d+j.val) at hi
    have mem : f s i ∈ Set.range (f t) := by rw [← e]; exact ⟨i,rfl⟩
    obtain ⟨k,hk⟩ := mem
    have ki := same t s k i hk
    subst k
    have eq := congrArg unpack hk
    rw [view,view,hi] at eq
    have val := congrArg Prod.fst eq
    rw [chosen,chosen] at val
    cases u : s j <;> cases v : t j <;> simp [u,v] at val ⊢

theorem family (n : Nat) (hn : 10 ≤ n) :
    ∃ (f : (Fin (6*((n-10)/6)) → Bool) → Fin (6*n) → Fin 7 × Fin n) (x y : Fin 7 × Fin n),
      (∀ s, Physical.valid (f s) ∧ f s ⟨0,by omega⟩ = x ∧ f s ⟨6*n-1,by omega⟩ = y) ∧
      Function.Injective (fun s => Set.range (f s)) := by
  let q := (n-10)/6
  have dw : n-6*q + 6*q = n := by unfold q; omega
  obtain ⟨d,a,xs,layout⟩ := build (n-6*q) q (by unfold q; omega) (by unfold q; omega)
  rw [dw] at layout
  exact realize layout layout.2.1 (by omega)

#print axioms family
end Splice.Windows
