module

public import Proof.Connect
public import Proof.Upper

@[expose] public section

namespace Thin
open Zebra

variable {r n h w m : ℕ} {A : Trace Point}

/-- Forget only the coordinate bounds. -/
def coords (z : Cell h w) : Point := (z.1.val,z.2.val)

theorem coords_inj : Function.Injective (@coords h w) := by
  intro x y p
  exact Prod.ext (Fin.ext (congrArg Prod.fst p)) (Fin.ext (congrArg Prod.snd p))

theorem bounded (z : Cell (3*r+1) n) : OnBoard r n (coords z) := ⟨z.1.isLt,z.2.isLt⟩

theorem widen {k : ℕ} {x : Point} (w : k ≤ n) (i : OnBoard r k x) : OnBoard r n x :=
  ⟨i.1,Nat.lt_of_lt_of_le i.2 w⟩

/-- Read the square at the same index in a bounded coordinate system. -/
theorem read_trail (p : Trail r n A) (e : m = A.n) :
    ∃ f : Fin m → Cell (3*r+1) n, IsPath (Leap r) f ∧ ∀ i, coords (f i) = A.f i.val := by
  have inside (i : Fin m) : OnBoard r n (A.f i.val) := p.1 ⟨i.val,by omega,rfl⟩
  let f (i : Fin m) : Cell (3*r+1) n :=
    (⟨(A.f i.val).1,(inside i).1⟩,⟨(A.f i.val).2,(inside i).2⟩)
  refine ⟨f,⟨?_,?_⟩,fun _ => rfl⟩
  · intro i j h
    exact Fin.ext (A.unique (show i.val<A.n by omega) (show j.val<A.n by omega)
      (congrArg coords h))
  intro i j h
  exact p.2 (x:=A.f i.val) (y:=A.f j.val) ⟨i.val,j.val,by omega,by omega,.inl h.symm,rfl,rfl⟩

theorem read_loop (p : Loop r n A) (e : m = A.n) (large : 3 ≤ m) :
    ClosedAt r (3*r+1) n m := by
  obtain ⟨f,h,t⟩ := read_trail (A:=A) (r:=r) (n:=n) ⟨p.1, fun _ _ s => p.2 s.edge⟩ e
  refine ⟨f,h,large,?_⟩
  intro i j hi hj
  change Jump r (coords (f i)) (coords (f j))
  rw [t,t]
  exact p.2 ⟨i.val,j.val,by omega,by omega,.inr (.inr ⟨hj,by omega⟩),rfl,rfl⟩

theorem fill (hr : 3 ≤ r) (q : ℕ) (hq : 0 < q) (fit : (4*r+2)*q ≤ n) :
    OpenAt r (3*r+1) n (2*(r+1)*((4*r+2)*q)) ∧
    ClosedAt r (3*r+1) n (2*(r+1)*((4*r+2)*q)-2) := by
  obtain ⟨⟨P,p,hp⟩,⟨C,c,hc⟩⟩ := two_tours hr q hq rfl
  have tp : Trail r n P := ⟨fun _ t => widen fit (p.1 t),p.2⟩
  have tc : Loop r n C := ⟨fun _ t => widen fit (c.1 t),c.2⟩
  have big : 5 ≤ 2*(r+1)*((4*r+2)*q) := by
    have j := repeat_wide r q hq
    have k := Nat.mul_le_mul_right ((4*r+2)*q) (show 1 ≤ 2*(r+1) by omega)
    rw [Nat.one_mul] at k
    omega
  obtain ⟨f,h,_⟩ := read_trail tp hp.symm
  exact ⟨⟨f,h⟩,read_loop tc (by omega) (by omega)⟩

/-- Literal optimal visits and exclusion of every longer sequence. -/
theorem exact_multiples (hr : 3 ≤ r) (q : ℕ) (hq : 0 < q) (e : n=(4*r+2)*q) :
    (OpenAt r (3*r+1) n (2*(r+1)*n) ∧
      ∀ m, OpenAt r (3*r+1) n m → m ≤ 2*(r+1)*n) ∧
    (ClosedAt r (3*r+1) n (2*(r+1)*n-2) ∧
      ∀ m, ClosedAt r (3*r+1) n m → m+2 ≤ 2*(r+1)*n) := by
  subst n
  have hn : 0 < (4*r+2)*q := by have := repeat_wide r q hq; omega
  have h := fill hr q hq (Nat.le_refl _)
  exact ⟨⟨h.1,fun _ => open_bound hr hn⟩,⟨h.2,fun _ => closed_bound hr hn⟩⟩

/-- One can even prescribe the ordered central jump, at any columns of
    the repeated board, provided it is legal and both ends are middle. -/
theorem prescribed (hr : 3 ≤ r) (q : ℕ) (hq : 0 < q) (e : n=(4*r+2)*q)
    (x y : Cell (3*r+1) n)
    (mx : r ≤ x.1.val ∧ x.1.val ≤ 2*r) (my : r ≤ y.1.val ∧ y.1.val ≤ 2*r)
    (j : Leap r x y) :
    ∃ f : Fin (2*(r+1)*n) → Cell (3*r+1) n, IsPath (Leap r) f ∧
      ∃ i k, i.val + 1 = (r+1)*n ∧ k.val = i.val+1 ∧ f i = x ∧ f k = y := by
  obtain ⟨P,p,L,lx,ly⟩ := forced_join hr q hq e (bounded x) (bounded y) mx my j
  obtain ⟨f,h,t⟩ := read_trail p L.symm
  have u := P.pos
  rw [Nat.mul_assoc,Nat.two_mul] at L
  let i : Fin (2*(r+1)*n) := ⟨(r+1)*n-1,by rw [Nat.mul_assoc,Nat.two_mul]; omega⟩
  let k : Fin (2*(r+1)*n) := ⟨(r+1)*n,by rw [Nat.mul_assoc,Nat.two_mul]; omega⟩
  exact ⟨f,h,i,k,by dsimp [i]; omega,by dsimp [i,k]; omega,
    coords_inj ((t i).trans lx),coords_inj ((t k).trans ly)⟩

theorem transpose {f : Fin m → Cell h w} (p : IsPath (Leap r) f) :
    IsPath (Leap r) (fun i => (f i).swap) := by
  refine ⟨fun i j e => p.1 (congrArg Prod.swap e),?_⟩
  intro i j h
  rcases p.2 i j h with t | t
  · exact .inr ⟨t.2,t.1⟩
  exact .inl ⟨t.2,t.1⟩

theorem open_flip : OpenAt r h w m ↔ OpenAt r w h m := by
  constructor <;> rintro ⟨f,p⟩ <;> exact ⟨_,transpose p⟩

theorem closed_flip : ClosedAt r h w m ↔ ClosedAt r w h m := by
  constructor <;> rintro ⟨f,p,k,c⟩ <;> refine ⟨_,transpose p,k,?_⟩ <;>
    intro i j hi hj <;> rcases c i j hi hj with t | t
  all_goals first | exact .inl ⟨t.2,t.1⟩ | exact .inr ⟨t.2,t.1⟩

end Thin
