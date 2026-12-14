module

public import Mark

@[expose] public section

/- Adapted from Project Lemma 024, Tight.lean. Reflect the eight rows about 7/2. -/

namespace ShortEight
open Zebra Finset
abbrev Cell8 (n : ℕ) := Cell 8 n
variable {n m : ℕ}
abbrev Slot (n : ℕ) := (Cell8 n × Bool) ⊕ (Cell8 n × Cell8 n)
def slot (s : Finset (Cell8 n)) (x y : (Cell8 n)) : Slot n :=
  if x ∈ s then .inl (x,true) else if y ∈ s then .inl (y,false)
  else if x.1.val < y.1.val then .inr (x,y) else .inr (y,x)
def slots (s : Finset (Cell8 n)) (E : Finset ((Cell8 n) × (Cell8 n))) := (s ×ˢ univ : Finset ((Cell8 n) × Bool)).disjSum E

structure Exact (s : Finset (Cell8 n)) (E : Finset ((Cell8 n) × (Cell8 n))) (m : ℕ) : Prop where
  ok : ∀ x y : (Cell8 n), Move x y → slot s x y ∈ slots s E
  size : (slots s E).card = m

variable {f : (Fin (m+1)) → (Cell8 n)} {x y z u v b : (Cell8 n)} {s : Finset (Cell8 n)} {E : Finset ((Cell8 n) × (Cell8 n))}
def edge (s : Finset (Cell8 n)) (f : (Fin (m+1)) → (Cell8 n)) (i : Fin m) := slot s (f i.castSucc) (f i.succ)
theorem inject (s : Finset (Cell8 n)) (p : IsPath Move f) : Function.Injective (edge s f) := by
  intro i j h
  have inj := p.1
  have left (e : f i.castSucc = f j.castSucc) : i=j := Fin.ext (congrArg (@Fin.val (m+1)) (inj e))
  have right (e : f i.succ = f j.succ) : i=j :=
    Fin.ext (Nat.succ.inj (congrArg Fin.val (inj e)))
  have swap (e : f i.castSucc = f j.succ) (d : f i.succ = f j.castSucc) : i=j := by
    have eq1 : i.val = j.val+1 := congrArg (@Fin.val (m+1)) (inj e)
    have eq2 : i.val+1 = j.val := congrArg (@Fin.val (m+1)) (inj d)
    omega
  unfold edge slot at h
  split_ifs at h <;> simp only [Sum.inl.injEq,Sum.inr.injEq,Prod.mk.injEq] at h <;>
    first | exact left h.1 | exact right h.1 | exact swap h.1 h.2 |
            exact swap h.2 h.1 | simp_all


theorem used (p : IsPath Move f) (a : Exact s E m) {t : Slot n} (ht : t ∈ slots s E) :
    ∃ i : Fin m, edge s f i = t := by
  have sub : univ.image (edge s f) ⊆ slots s E := by
    intro q hq
    obtain ⟨i,_,rfl⟩ := mem_image.mp hq
    exact a.ok _ _ (p.2 _ _ rfl)
  have eq := eq_of_subset_of_card_le sub (by
    rw [a.size,card_image_of_injective _ (inject s p),card_univ,Fintype.card_fin])
  rw [←eq] at ht
  exact (mem_image.mp ht).imp (fun i h => h.2)

def Link (f : (Fin (m+1)) → (Cell8 n)) (x y : (Cell8 n)) := ∃ i j : (Fin (m+1)),
  f i=x ∧ f j=y ∧ (i.val+1=j.val ∨ j.val+1=i.val)
def Full (f : (Fin (m+1)) → (Cell8 n)) (x : (Cell8 n)) := ∃ u v, Link f x u ∧ Link f x v ∧ u≠v

theorem Link.rev (e : Link f x y) : Link f y x := by
  obtain ⟨i,j,a,b,c⟩ := e
  exact ⟨j,i,b,a,c.symm⟩

theorem Link.valid (e : Link f x y) (p : IsPath Move f) : Move x y := by
  obtain ⟨i,j,rfl,rfl,h|h⟩ := e
  · exact p.2 _ _ h.symm
  · exact move_symm (p.2 _ _ h.symm)


theorem high (p : IsPath Move f) (t : Exact s E m) (hx : x ∈ s) : Full f x := by
  have a (b : Bool) : (.inl (x,b) : Slot n) ∈ slots s E := by simp [slots,hx]
  obtain ⟨i,h⟩ := used p t (a true)
  obtain ⟨j,k⟩ := used p t (a false)
  have hi : f i.castSucc = x := by
    unfold edge slot at h
    split_ifs at h <;> simp_all
  have hj : f j.succ = x := by
    unfold edge slot at k
    split_ifs at k <;> simp_all
  refine ⟨_,_,⟨i.castSucc,i.succ,hi,rfl,.inl rfl⟩,⟨j.succ,j.castSucc,hj,rfl,.inr rfl⟩,?_⟩
  intro eq
  have eq1 : i.val = j.val+1 := congrArg (@Fin.val (m+1)) (p.1 (hi.trans hj.symm))
  have eq2 : i.val+1 = j.val := congrArg (@Fin.val (m+1)) (p.1 eq)
  omega


theorem outside (p : IsPath Move f) (t : Exact s E m) (hx : (x,y) ∈ E) : Link f x y := by
  obtain ⟨i,h⟩ := used p t (t:=.inr (x,y)) (by simpa [slots] using hx)
  unfold edge slot at h
  split_ifs at h <;> simp at h
  · exact ⟨_,_,h.1,h.2,.inl rfl⟩
  · exact ⟨_,_,h.1,h.2,.inr rfl⟩
noncomputable def idx (f : (Fin (m+1)) → (Cell8 n)) (x : (Cell8 n)) := (Function.invFun f x).val

theorem pos (p : IsPath Move f) (i : (Fin (m+1))) : idx f (f i)=i.val := by
  unfold idx
  rw [Function.leftInverse_invFun p.1 i]

theorem apart (p : IsPath Move f) (e : Link f x y) :
    idx f x + 1 = idx f y ∨ idx f y + 1 = idx f x := by
  obtain ⟨i,j,rfl,rfl,d⟩ := e
  rwa [pos p,pos p]

theorem distinct (p : IsPath Move f) (e : Link f x y) (g : Link f x z) (ne : y≠z) :
    idx f y ≠ idx f z := by
  obtain ⟨_,i,_,rfl,_⟩ := e
  obtain ⟨_,j,_,rfl,_⟩ := g
  rw [pos p,pos p]
  exact fun h => ne (congrArg f (Fin.ext h))

theorem exclude (p : IsPath Move f) (e : Link f y u) (g : Link f y v)
    (ne : u≠v ∧ u≠x ∧ v≠x) : ¬Link f x y := by
  intro d
  have := distinct p e g ne.1
  have := distinct p e d.rev ne.2.1
  have := distinct p g d.rev ne.2.2
  have := apart p e
  have := apart p g
  have := apart p d
  omega

theorem force (p : IsPath Move f) (full : Full f x)
    (only : ∀ w, Move x w → Link f x w → w=y ∨ w=z) :
    Link f x y ∧ Link f x z := by
  obtain ⟨u,v,e,g,d⟩ := full
  rcases only u (e.valid p) e with rfl|rfl <;>
    rcases only v (g.valid p) g with rfl|rfl <;> simp_all

theorem endpoints (even : m%2=0) (p : IsPath Move f) : Splice.col (f 0) = Splice.col (f (Fin.last m)) := by
  have parity (i : ℕ) (hi : i < (m+1)) :
      if i%2 = 0 then Splice.col (f ⟨i,hi⟩) = Splice.col (f 0)
      else Splice.col (f ⟨i,hi⟩) + Splice.col (f 0) = 1 := by
    induction i with
    | zero => rfl
    | succ i ih =>
      have prev : i < (m+1) := by omega
      have step := Splice.flip _ _ (p.2 ⟨i,prev⟩ ⟨i+1,hi⟩ rfl)
      specialize ih prev
      split_ifs at ih ⊢ <;> omega
  exact (show Splice.col (f (Fin.last m)) = Splice.col (f 0) from by simpa [even,Fin.last] using parity m (by omega)).symm

theorem internal (even : m%2=0) (p : IsPath Move f) (e : Link f x y) (c : Splice.col (f 0) ≠ Splice.col x) :
    Full f x := by
  obtain ⟨i,_,rfl,_⟩ := e
  have l : i.val ≠ 0 := fun h => c (congrArg (fun k => Splice.col (f k)) (show 0=i from Fin.ext h.symm))
  have r : i.val ≠ m := fun h => c ((endpoints even p).trans (congrArg (fun k => Splice.col (f k)) (show Fin.last m=i from Fin.ext h.symm)))
  let j : (Fin (m+1)) := ⟨i.val-1,by omega⟩
  let k : (Fin (m+1)) := ⟨i.val+1,by omega⟩
  exact ⟨f j,f k,⟨i,j,rfl,rfl,.inr (by unfold j; simp; omega)⟩,⟨i,k,rfl,rfl,.inl rfl⟩,
    fun h => by have eq : i.val-1=i.val+1 := congrArg (@Fin.val (m+1)) (p.1 h); omega⟩

noncomputable def index (f : (Fin (m+1)) → (Cell8 n)) (r : Bool) (x : (Cell8 n)) :=
  if r then (idx f x : ℤ) else -(idx f x : ℤ)

theorem start (p : IsPath Move f) (e : Link f x y) :
    ∃ r, index f r x < index f r y ∧ index f r x < index f r y := by
  rcases apart p e with h|h
  · exact ⟨true,by simp [index]; omega⟩
  · exact ⟨false,by simp [index]; omega⟩

theorem advance (p : IsPath Move f) (e : Link f x y) (g : Link f y z) (n : x ≠ z)
    {r : Bool} (lt : index f r b < index f r y ∧ index f r x < index f r y) :
    index f r b < index f r z ∧ index f r y < index f r z := by
  have := apart p e
  have := apart p g
  have := distinct p e.rev g n
  have t : index f r y < index f r z := by
    cases r <;> simp only [index,Bool.false_eq_true,ite_false,ite_true] at lt ⊢ <;> omega
  exact ⟨lt_trans lt.1 t,t⟩

theorem limited (p : IsPath Move f) (full : Full f x)
    (only : ∀ w, Move x w → Link f x w → w=y) : False := by
  obtain ⟨u,v,e,g,d⟩ := full
  exact d ((only u (e.valid p) e).trans (only v (g.valid p) g).symm)

def mirror (x : Cell8 n) : Cell8 n := (⟨7-x.1.val,by omega⟩, x.2)

theorem reflect (p : IsPath Move f) (h : Splice.col (f 0) ≠ 0) :
    IsPath Move (mirror ∘ f) ∧ Splice.col ((mirror ∘ f) 0) = 0 := by
  refine ⟨⟨fun i j e => p.1 ?_, ?_⟩, ?_⟩
  · have inv (x : Cell8 n) : mirror (mirror x) = x := by
      apply Prod.ext
      · apply Fin.ext; simp only [mirror]; omega
      · rfl
    exact (inv _).symm.trans ((congrArg mirror e).trans (inv _))
  · intro i j hj
    have H := p.2 i j hj
    let d := fun (u v : ℕ) => max u v - min u v
    have eq (x y : Fin 8) : d (7-x.val) (7-y.val) = d x.val y.val := by unfold d; omega
    change (d (7-(f i).1.val) (7-(f j).1.val)=2 ∧ d (f i).2.val (f j).2.val=3) ∨
      (d (7-(f i).1.val) (7-(f j).1.val)=3 ∧ d (f i).2.val (f j).2.val=2)
    rw [eq]
    exact H
  · simp only [Function.comp_apply,mirror,Splice.col] at h ⊢
    omega

theorem bound (deny : ∀ g : Fin (m+1) → Cell8 n, IsPath Move g → Splice.col (g 0) = 0 → False)
    {k} (hp : HasZebraPath 8 n k) : k ≤ m := by
  by_contra! hi
  obtain ⟨p,hp⟩ := hp
  have q := path_shorten (show m+1 ≤ k by omega) hp
  by_cases h : Splice.col (p (Fin.castLE (show m+1 ≤ k by omega) 0)) = 0
  · exact deny _ q h
  · exact deny _ (reflect q h).1 (reflect q h).2
#print axioms high
#print axioms outside
#print axioms internal
#print axioms bound
end ShortEight

