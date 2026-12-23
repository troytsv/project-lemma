module

public import Lemma029.Kernel

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

variable {n : ℕ} {A B : Type} [Fintype A] [Fintype B]
variable (rule : Rule)
variable {R : Rel A} {S : Rel B} {r s : ℝ}

open scoped Sym2
open Nut19

def distinct (rule : Rule) (A B : Type) [Fintype A] [Fintype B] (n : ℕ) (r s : ℝ) : Prop :=
  (n-1:ℝ)*(r + Fintype.card B) ≠ 2*Fintype.card A + rule.val n*s

def degree (G : SimpleGraph A) (i : A) : ℝ := row G.Adj (fun _ => 1) i

theorem degreeIso (G : SimpleGraph A) (f : G ≃g G) (x : A) :
    degree G x = degree G (f x) := by
  apply Fintype.sum_equiv f.toEquiv
  intro y
  simp only [show f.toEquiv y = f y from rfl,f.map_rel_iff]

theorem degPoint (F : Good R r) (H : Good S s) (i : Fin n) (a : A) :
    degree (graph rule n F H) (.inl (i,a)) = (n-1:ℝ)*(r+Fintype.card B) := by
  have e : (fun _ : V n A B => (1:ℝ)) = extend A B (fun _ => 1) (fun _ => 1) := by
    funext x; cases x <;> rfl
  rw [degree,e,pointEq rule,starConst,sum_const,card_univ,Fintype.card_fin,nsmul_eq_mul]
  ring

theorem degPair (hn : 5≤n) (F : Good R r) (H : Good S s) (p : Pair n) (b : B) :
    degree (graph rule n F H) (.inr (p,b)) = 2*Fintype.card A + rule.val n*s := by
  have e : (fun _ : V n A B => (1:ℝ)) = extend A B (fun _ => 1) (fun _ => 1) := by
    funext x; cases x <;> rfl
  rw [degree,e,pairEq rule,(rule.good hn).reg p,endsConst]
  ring

theorem invariant (hn : 5≤n) (F : Good R r) (H : Good S s) (ne : distinct rule A B n r s)
    (f : Aut rule n F H) (x : V n A B) : color (f x) = color x := by
  have d := degreeIso _ f x
  generalize f x = y at d ⊢
  rcases x with ⟨i,a⟩|⟨p,b⟩ <;> rcases y with ⟨j,c⟩|⟨q,e⟩
  · rfl
  · rw [degPoint rule,degPair rule hn] at d; exact (ne d).elim
  · rw [degPoint rule,degPair rule hn] at d; exact (ne d.symm).elim
  · rfl

theorem verticesIf [Nonempty A] [Nonempty B] (hn : 5≤n)
    (F : Good R r) (H : Good S s) (keep : ∀ f : Aut rule n F H, ∀ x, color (f x) = color x) :
    HasVertexOrbits (graph rule n F H) 2 := by
  refine ⟨color,?_,fun x y => ⟨vertexTrans rule F H,?_⟩⟩
  · obtain ⟨a⟩ := ‹Nonempty A›
    obtain ⟨b⟩ := ‹Nonempty B›
    let i : Fin n := ⟨0,by omega⟩
    let j : Fin n := ⟨1,by omega⟩
    have h : i ≠ j := by simp [i,j]
    intro k; fin_cases k
    · exact ⟨.inl (i,a),rfl⟩
    · exact ⟨.inr (edge i j h,b),rfl⟩
  · rintro ⟨f,rfl⟩
    exact (keep f x).symm

theorem vertices [Nonempty A] [Nonempty B] (hn : 5≤n)
    (F : Good R r) (H : Good S s) (ne : distinct rule A B n r s) :
    HasVertexOrbits (graph rule n F H) 2 :=
  verticesIf rule hn F H (invariant rule hn F H ne)

namespace Split

variable {W : Type} (G : SimpleGraph W) (cls : W → Fin 2)

def kind (x y : W) : Fin 3 := ⟨(cls x).val + (cls y).val,by omega⟩

def edgeKind (e : G.edgeSet) : Fin 3 :=
  Sym2.lift ⟨kind cls, fun u v => Fin.ext (Nat.add_comm (cls u).val (cls v).val)⟩ e.val

variable (move : ∀ {x y u v}, G.Adj x y → G.Adj u v → cls x = cls u → cls y = cls v →
  ∃ f : G ≃g G, f x = u ∧ f y = v)
variable (inv : ∀ f : G ≃g G, ∀ x, cls (f x) = cls x)

include move inv in
theorem edgeEq {x y u v : W} (h : G.Adj x y) (k : G.Adj u v) :
    kind cls x y = kind cls u v ↔ ∃ f : G ≃g G, s(f x,f y) = s(u,v) := by
  have t : kind cls x y = kind cls u v ↔
      (cls x = cls u ∧ cls y = cls v) ∨ (cls x = cls v ∧ cls y = cls u) := by
    simp only [kind,Fin.ext_iff]; omega
  rw [t]
  constructor
  · rintro (⟨a,b⟩ | ⟨a,b⟩)
    · obtain ⟨f,fx,fy⟩ := move h k a b
      exact ⟨f,by rw [fx,fy]⟩
    · obtain ⟨f,fx,fy⟩ := move h k.symm a b
      exact ⟨f,by rw [fx,fy,Sym2.eq_swap]⟩
  · rintro ⟨f,e⟩
    rcases (Sym2.eq.trans Sym2.rel_iff).mp e with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
    · exact .inl ⟨(inv f x).symm,(inv f y).symm⟩
    · exact .inr ⟨(inv f x).symm,(inv f y).symm⟩

include move inv in
theorem edges (hits : ∀ c : Fin 3, ∃ x y, G.Adj x y ∧ kind cls x y = c) :
    HasEdgeOrbits G 3 := by
  refine ⟨edgeKind G cls,?_,?_⟩
  · intro c; obtain ⟨x,y,e,h⟩ := hits c
    exact ⟨⟨s(x,y),e⟩,h⟩
  rintro ⟨u,hu⟩ ⟨v,hv⟩
  induction u using Sym2.inductionOn with
  | _ x y =>
    induction v using Sym2.inductionOn with
    | _ i j =>
      apply (edgeEq G cls move inv (x:=x) (y:=y) (u:=i) (v:=j) hu hv).trans
      apply exists_congr
      intro f
      rw [Subtype.ext_iff]; rfl

end Split

theorem edgesIf [Nonempty A] [Nonempty B] (hn : 5≤n)
    (F : Good R r) (H : Good S s) (keep : ∀ f : Aut rule n F H, ∀ x, color (f x) = color x) :
    HasEdgeOrbits (graph rule n F H) 3 := by
  refine Split.edges _ color (fun {x y u v} => dartTrans rule F H) keep ?_
  obtain ⟨a⟩ := ‹Nonempty A›
  obtain ⟨b⟩ := ‹Nonempty B›
  obtain ⟨c,ac⟩ := F.neighbor a
  obtain ⟨d,bd⟩ := H.neighbor b
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have h : i≠j := by simp [i,j]
  let p := edge i j h
  obtain ⟨q,pq⟩ := (rule.good hn).neighbor p
  intro z; fin_cases z
  · refine ⟨.inl (i,a),.inl (j,c),?_,rfl⟩
    exact ⟨h,ac⟩
  · refine ⟨.inl (i,a),.inr (p,b),?_,rfl⟩
    exact (inside h i).mpr (.inl rfl)
  · refine ⟨.inr (p,b),.inr (q,d),?_,rfl⟩
    exact ⟨pq,bd⟩

theorem edges [Nonempty A] [Nonempty B] (hn : 5≤n)
    (F : Good R r) (H : Good S s) (ne : distinct rule A B n r s) :
    HasEdgeOrbits (graph rule n F H) 3 :=
  edgesIf rule hn F H (invariant rule hn F H ne)

end NutInc
