module

public import Proof.Expand
public import Proof.ClipS

@[expose] public section

namespace Thin.Cord
open Fold ThinWrap Peel

def ribbonKey (r : Int) (p q : Dot) : Dot := (min p.1 q.1,min p.2 q.2-2*r)

def same (a : Int) (p : Dot) := (p.1+p.2)%2=a

variable {p q u v : Dot} {r a l h b c : Int} {A : Zone}

private theorem aligned (s : same a p) (z : diag p q) (t : same a u) (w : diag u v)
    (e : ribbonKey r p q = ribbonKey r u v) : p=u ∨ p=v := by
  simp only [diag,same,ribbonKey,Prod.mk.injEq] at *
  simp only [Prod.ext_iff]
  omega

private theorem foot (s : same a p) (d : diag p q) : Leg r a p (ribbonKey r p q) := by
  unfold same at s
  simp only [Leg,col,ite_eq_left s,ribbonKey]
  unfold diag at d; omega

def box (l h b c : Int) (p : Dot) := l≤p.1 ∧ p.1≤h ∧ b≤p.2 ∧ p.2≤c
def dots (a l h b c : Int) (p : Dot) := box l h b c p ∧ same a p
def mesh (r l h b c : Int) (q : Dot) := box l (h-1) (b-2*r) (c-1-2*r) q

/-- An edge joining two marks in the strip uses the layer and column
    minima. The family bit selects a unique diagonal of that unit square. -/
theorem ribbon (L : Rope A p q) (bound : ∀ x, A x → dots a l h b c x) (r : Int) :
    Chain r a A (mesh r l h b c) p q := by
  obtain ⟨Q,fs,ft,mem,step⟩ := L.ordered
  have ok (i : Nat) (e : i<Q.n) := bound _ ((mem _).1 ⟨i,e,rfl⟩)
  have next (i : Nat) (e : i+1<Q.n) : diag (Q.f i) (Q.f (i+1)) :=
    step (x:=Q.f i) (y:=Q.f (i+1)) ⟨i,i+1,by omega,e,.inl rfl,rfl,rfl⟩
  apply expand Q fs ft mem (fun i => ribbonKey r (Q.f i) (Q.f (i+1)))
  · intro i hi
    have m := ok i (by omega)
    have n := ok (i+1) hi
    have d := next i hi
    refine ⟨?_,foot m.2 d,?_⟩
    · simp only [dots,box,diag] at m n d
      simp only [mesh,box,ribbonKey];omega
    rw [show ribbonKey r (Q.f i) (Q.f (i+1)) = ribbonKey r (Q.f (i+1)) (Q.f i) by
      simp only [ribbonKey,Prod.ext_iff];omega]
    exact foot n.2 d.flip
  intro i j hi hj e
  have s := aligned (ok i (by omega)).2 (next i hi) (ok j (by omega)).2 (next j hj) e
  have t := aligned (ok j (by omega)).2 (next j hj) (ok i (by omega)).2 (next i hi) e.symm
  rcases s with d|d
  · exact Q.unique (by omega) (by omega) d
  rcases t with u|u
  · exact (Q.unique (by omega) (by omega) u).symm
  have := Q.unique (by omega) hj d
  have := Q.unique (by omega) hi u
  omega

theorem flatDots (s : dots a l (l+1) b c p) (t : dots a l (l+1) b c q)
    (ls : p.2=b) (rt : q.2=c) : Rope (dots a l (l+1) b c) p q := by
  simp only [dots,box,same] at s t
  have bit : a=0 ∨ a=1 := by omega
  have L : Rope (flat (l+1-a) b c) (p.1+1-a,p.2) (q.1+1-a,q.2) := by
    apply flatRun <;> simp only [flat] <;> omega
  have lifted : Rope (dots a l (l+1) b c) (p.1+1-a-1+a,p.2) (q.1+1-a-1+a,q.2) := by
    refine L.transform (fun z => (z.1-1+a,z.2)) (fun z => (z.1+1-a,z.2)) ?_ ?_ ?_ ?_
    · intro u; apply Prod.ext <;> dsimp only <;> first | rfl | omega
    · intro u; apply Prod.ext <;> dsimp only <;> first | rfl | omega
    · intro u; simp only [flat,dots,box,same]
      rcases bit with rfl|rfl <;> omega
    · intro u v g; simp only [diag] at g ⊢; omega
  exact lifted.same (fun _ => Iff.rfl) (by apply Prod.ext <;> first | rfl | (simp only;omega))
    (by apply Prod.ext <;> first | rfl | (simp only;omega))

end Thin.Cord
