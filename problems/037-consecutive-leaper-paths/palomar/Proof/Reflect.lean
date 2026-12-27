module

public import Proof.Outward

@[expose] public section

namespace Thin
open Site

/-- Reverse the current strip only. Marks lie on levels, auxiliaries lie
    between levels. Thus the two reflection constants differ by one. -/
def reflect (h : Nat) : Site → Site
  | mark i x => mark (h-i) x
  | aux k x => aux (h-1-k) x

variable {r a h k b n : Nat} {A : Trace Site} {x y : Site}

theorem twice (hx : Fits a 0 n h x) : reflect h (reflect h x) = x := by
  cases x with
  | mark i t =>
    simp only [Fits] at hx
    exact congrArg (fun j => mark j t) (show h-(h-i)=i by omega)
  | aux i t =>
    simp only [Fits] at hx
    exact congrArg (fun j => aux j t) (show h-1-(h-1-i)=i by omega)

theorem reflect_near (hx : Fits a 0 n h x) (hy : Fits a 0 n h y)
    (d : Near r x y) : Near r (reflect h x) (reflect h y) := by
  cases x <;> cases y <;> simp only [Fits,reflect,Near] at hx hy d ⊢
  all_goals exact ⟨by omega,by omega,d.2.2⟩

theorem reflected (F : Strip r a 0 n h A) (ha : a<2) (hb : b=(a+h)%2) :
    ∃ B : Trace Site, B.n=A.n ∧ Strip r b 0 n h B ∧
      ∀ ⦃u v⦄, A.Edge u v → B.Edge (reflect h u) (reflect h v) := by
  have inj : ∀ ⦃u v⦄, A.Has u → A.Has v → reflect h u = reflect h v → u = v := by
    intro u v hu hv e
    exact (twice (F.inside hu)).symm.trans ((congrArg (reflect h) e).trans (twice (F.inside hv)))
  refine ⟨A.map _ inj,rfl,⟨?_,?_,?_⟩,fun _ _ e => Trace.map_edge e⟩
  · intro u t
    obtain ⟨z,hz,rfl⟩ := Trace.map_has.1 t
    have q := F.inside hz
    cases z <;> simp only [Fits,reflect] at q ⊢ <;> omega
  · intro i z hi l g p
    apply Trace.map_has.2
    exact ⟨mark (h-i) z,F.covers _ _ (by omega) l g (by omega),
      congrArg (fun j => mark j z) (show h-(h-i)=i by omega)⟩
  rintro _ _ ⟨i,j,hi,hj,d,rfl,rfl⟩
  have e : A.Edge (A.f i) (A.f j) := ⟨i,j,hi,hj,d,rfl,rfl⟩
  exact reflect_near (F.inside e.left) (F.inside e.right) (F.legal e)

theorem flip_block (F : Block r a h 0 A) (hh : 0<h) (ha : a<2) (hb : b=(a+h)%2) :
    ∃ B, Block r b h (h-1) B := by
  obtain ⟨B,sz,strip,lift⟩ := reflected F.strip ha hb
  have atPort (z : Nat) : reflect h (atLayer a 0 z) = atLayer b (h-1) z := by
    simp only [atLayer,reflect,mark.injEq,and_true]
    omega
  refine ⟨B,⟨sz.trans F.size,strip,⟨?_,?_⟩,?_,?_⟩⟩
  · have e := lift F.ports.left
    rw [atPort] at e
    exact e
  · have e := lift F.ports.right
    rw [atPort] at e
    exact e
  · intro z hz par
    obtain ⟨u,v,_⟩ := F.lower z hz (by omega)
    have i := lift u
    have j := lift v
    simp only [reflect,Nat.sub_self] at i j
    exact ⟨i,j,by intro eq; have := (mark.inj eq).2; omega⟩
  intro z hz par
  obtain ⟨u,v,_⟩ := F.upper z hz (by omega)
  exact ⟨lift u,lift v,by intro eq; have := (mark.inj eq).2; omega⟩

/-- Choose the attachment layer before building the alternating cycle. -/
theorem choose_layer (hr : 3 ≤ r) (ha : a < 2) (hk : k < r) :
    ∃ A, Block r a r k A := by
  let p := (a+(k+1))%2
  have hp : p=(a+(k+1))%2 := rfl
  have lp : p<2 := by omega
  obtain ⟨A,F⟩ := block_base hr lp
  obtain ⟨B,G⟩ := more_levels hr lp (by decide) F k
  rw [Nat.add_comm 1 k] at G
  obtain ⟨C,H⟩ := flip_block G (by omega) lp (show a=(p+(k+1))%2 by omega)
  obtain ⟨D,J⟩ := more_levels hr ha (show 0<k+1 by omega) H (r-(k+1))
  rw [show k+1-1=k by omega,show k+1+(r-(k+1))=r by omega] at J
  exact ⟨D,J⟩

end Thin
