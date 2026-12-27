import DMarkLens
namespace Current.Lens
open Interval Watch
noncomputable section
variable {i j k n q u v w x y z h b g r : Nat} {P Q : Pos}

variable {a : Action} {s : State} {p : Table} {b : Bool} {d : Role}
         {V : Nat → Prop} {t f m : Nat} {c : Script}

theorem weaken {j k r w : Nat} (h : j &&& k=j) (u : r &&& w=r)
    (v : Watch.fits k w d b=true) : Watch.fits j r d b=true := by
  by_cases q : d.site=true
  · cases b
    · simp [Watch.fits,q] at v ⊢
      rcases v with v|v
      · exact .inl v
      apply Or.inr
      have z := congrArg (fun n:Nat=>n.testBit d.prior) u
      simpa [v] using z.symm
    simp [Watch.fits,q] at v ⊢
    calc j &&& d.next = (j &&& k) &&& d.next := by rw [h]
         _ = 0 := by rw [Nat.and_assoc,v,Nat.and_zero]
  simp [Watch.fits,q]

theorem insert {n : Nat} (v : Reads p V c t) (h : added a b p s y z)
    (d : a.shift b 1 s.front=n) :
    V z ↔ (a.fresh=true ∧ finish t s.odd c n=1) ∨ V y := by
  unfold added at h
  split at h
  · next e =>
      obtain ⟨_,_,_,x,w⟩ := h
      rw [v.2.2.1 _ _ _ _ w,v.2.2.2 _ _ _ _ x,d, e, and_iff_right rfl]
  next e => rw [h,iff_false_intro e,false_and,false_or]

variable {l : List Tile} {D : Order} {u : Tile}

theorem Tracks.ones (v : Tracks t P p l c) : run (feed P) l 1=1 := by
  induction v with
  | stop => rfl
  | @next p l r a u w k v _ ih =>
    obtain ⟨_,z,_⟩ := v.link
    rw [run,(z (feed P u)).2,ih]

def allowed (P : Pos) (l : List Tile) (s : State) :=
  ∀ x∈l, Watch.fits s.ban s.need x.d (feed P x)=true

def settled (p : Table) (P : Pos) (l : List Tile) (t : Nat) (c : Script) (V : Nat → Prop) :=
  ∀ s, mem p s → allowed P l s → (run (feed P) l s.pos=1 ↔
     V s.old ∨ root t c s.hit s.odd s.front)

theorem reuse (y : Tracks t P p l c) (v : Reads p V c t) (g : settled p P l t c V)
    (d : holds p s) (q : allowed P l s) :
    run (feed P) l s.pos=1 ↔ V s.old ∨ root t c s.hit s.odd s.front := by
  rcases d with ⟨e,h⟩|⟨z,d,r,b,h,w,x,k,j⟩
  · rw [e,y.ones,iff_true_intro (Eq.refl (1:Nat)),true_iff]
    rcases h with a|a
    · exact Or.inr (a.symm ▸ hit t c s.odd s.front)
    exact Or.inl (a.symm ▸ v.2.1)
  rw [←h,←j,←w,←x,←k]
  exact g z d (fun i m=>weaken r b (q i m))

theorem afterAllowed (o : List.Pairwise (connected D) (u::l))
    (d : down D (u::l) P) (h : allowed P (u::l) s) :
    allowed P l (s.after u.t u.d a (feed P u) z) := by
  rw [List.pairwise_cons] at o
  intro j m
  apply remains (h j (by simp [m]))
  · intro b e k f g
    simp [feed,b,e] at k f
    exact f (d u.x j.x ⟨u,by simp,b,rfl⟩ ⟨j,by simp [m],e,rfl⟩ k
      ((o.1 j m b e).1.mpr g))
  · intro b e k f g
    simp [feed,b,e] at k f
    exact f (d j.x u.x ⟨j,by simp [m],e,rfl⟩ ⟨u,by simp,b,rfl⟩ k
      ((o.1 j m b e).2.mpr g))
end
end Current.Lens

