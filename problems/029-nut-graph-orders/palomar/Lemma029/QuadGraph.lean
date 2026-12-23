module

public import Lemma029.QuadLinear
public import Lemma029.Family

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

namespace Quad

variable {X Y : Type} [Fintype X] [Fintype Y]
variable {R : Rel X} {S : Rel Y} {r s : ℝ}

abbrev V (X Y : Type) := (L × X) ⊕ (Q × Y)

def adj (R : Rel X) (S : Rel Y) : Rel (V X Y)
  | .inl u,.inl v => times (rel meet) R u v
  | .inr u,.inr v => times (rel close) S u v
  | .inl (i,_),.inr (e,_) | .inr (e,_),.inl (i,_) => flag i e

def graph (F : Good R r) (H : Good S s) : SimpleGraph (V X Y) where
  Adj := adj R S
  symm := by
    constructor
    rintro (⟨i,a⟩|⟨p,b⟩) (⟨j,c⟩|⟨q,d⟩) e
    · exact ⟨goodA.sym e.1,F.sym e.2⟩
    · exact e
    · exact e
    · exact ⟨goodB.sym e.1,H.sym e.2⟩
  loopless := by
    constructor
    rintro (⟨i,a⟩|⟨p,b⟩) e
    · exact noX _ e.1
    · exact noY p e.1

abbrev Aut (F : Good R r) (H : Good S s) := graph F H ≃g graph F H

def iso (F : Good R r) (H : Good S s) (p : Sym)
    (u : Equiv.Perm X) (v : Equiv.Perm Y) (hu : preserves R u) (hv : preserves S v) :
    Aut F H where
  toEquiv := Equiv.sumCongr (p.x.prodCongr u) (p.y.prodCongr v)
  map_rel_iff' := by
    rintro (⟨i,a⟩|⟨e,b⟩) (⟨j,c⟩|⟨f,d⟩)
    · exact and_congr (show rel meet (p.x i) (p.x j) ↔ rel meet i j by rw [rel,rel,p.line]) (hu a c)
    · exact show flag (p.x i) (p.y f) ↔ flag i f by rw [p.ok]
    · exact show flag (p.x j) (p.y e) ↔ flag j e by rw [p.ok]
    · exact and_congr (show rel close (p.y e) (p.y f) ↔ rel close e f by rw [rel,rel,p.form]) (hv b d)

def color : V X Y → Fin 2
  | .inl _ => 0
  | .inr _ => 1

theorem vertexTrans (F : Good R r) (H : Good S s) {x y : V X Y} (e : color x = color y) :
    ∃ f : Aut F H, f x = y := by
  rcases x with ⟨i,a⟩|⟨p,b⟩ <;> rcases y with ⟨j,c⟩|⟨q,d⟩ <;> simp [color] at e
  · obtain ⟨u,h,g⟩ := F.trans a c
    obtain ⟨p,hp⟩ := line i
    obtain ⟨q,hq⟩ := line j
    refine ⟨iso F H (p.mul q.inv) u (Equiv.refl Y) h (fun _ _ => Iff.rfl),?_⟩
    exact congrArg Sum.inl (Prod.ext (q.x.symm_apply_eq.mpr (hp.trans hq.symm)) g)
  · obtain ⟨u,h,g⟩ := H.trans b d
    obtain ⟨x,hx⟩ := form p
    obtain ⟨y,hy⟩ := form q
    let f := x.mul y.inv
    have z : f.y p = q := y.y.symm_apply_eq.mpr (hx.trans hy.symm)
    refine ⟨iso F H f (Equiv.refl X) u (fun _ _ => Iff.rfl) h,?_⟩
    exact congrArg Sum.inr (Prod.ext z g)

theorem flagIso (F : Good R r) (H : Good S s) {i j : L} {p q : Q} {a c : X} {b d : Y}
    (x : flag i p) (y : flag j q) :
    ∃ f : Aut F H, f (.inl (i,a)) = .inl (j,c) ∧ f (.inr (p,b)) = .inr (q,d) := by
  obtain ⟨m,mi,mp⟩ := onI x
  obtain ⟨n,nj,nq⟩ := onI y
  let w := m.mul n.inv
  have wi : w.x i = j := n.x.symm_apply_eq.mpr (mi.trans nj.symm)
  have wp : w.y p = q := n.y.symm_apply_eq.mpr (mp.trans nq.symm)
  obtain ⟨u,h,g⟩ := F.trans a c
  obtain ⟨v,k,l⟩ := H.trans b d
  exact ⟨iso F H w u v h k,congrArg Sum.inl (Prod.ext wi g),congrArg Sum.inr (Prod.ext wp l)⟩

theorem dartTrans (F : Good R r) (H : Good S s) {x y u v : V X Y}
    (e : (graph F H).Adj x y) (g : (graph F H).Adj u v)
    (a : color x = color u) (b : color y = color v) :
    ∃ f : Aut F H, f x = u ∧ f y = v := by
  rcases x with ⟨i,c⟩|⟨p,d⟩ <;> rcases y with ⟨j,l⟩|⟨q,m⟩ <;>
    rcases u with ⟨k,t⟩|⟨w,h⟩ <;> rcases v with ⟨z,o⟩|⟨r',s'⟩ <;> simp [color] at a b
  · change meet i j ∧ R c l at e
    change meet k z ∧ R t o at g
    obtain ⟨c₁,h₁,h₂⟩ := onX e.1
    obtain ⟨c₂,g₁,g₂⟩ := onX g.1
    let p := c₁.mul c₂.inv
    have pi : p.x i = k := c₂.x.symm_apply_eq.mpr (h₁.trans g₁.symm)
    have pj : p.x j = z := c₂.x.symm_apply_eq.mpr (h₂.trans g₂.symm)
    obtain ⟨f,hf,fc,fl⟩ := F.act e.2 g.2
    exact ⟨iso F H p f (Equiv.refl Y) hf (fun _ _ => Iff.rfl),
      congrArg Sum.inl (Prod.ext pi fc),congrArg Sum.inl (Prod.ext pj fl)⟩
  · exact flagIso F H e g
  · obtain ⟨f,x,y⟩ := flagIso F H (i:=j) (j:=z) (a:=l) (c:=o) (b:=d) (d:=h) (p:=p) (q:=w) e g
    exact ⟨f,y,x⟩
  · change close p q ∧ S d m at e
    change close w r' ∧ S h s' at g
    obtain ⟨c₁,h₁,h₂⟩ := onY e.1
    obtain ⟨c₂,g₁,g₂⟩ := onY g.1
    let z := c₁.mul c₂.inv
    have zp : z.y p = w := c₂.y.symm_apply_eq.mpr (h₁.trans g₁.symm)
    have zq : z.y q = r' := c₂.y.symm_apply_eq.mpr (h₂.trans g₂.symm)
    obtain ⟨f,hf,fd,fm⟩ := H.act e.2 g.2
    exact ⟨iso F H z (Equiv.refl X) f (fun _ _ => Iff.rfl) hf,
      congrArg Sum.inr (Prod.ext zp fd),congrArg Sum.inr (Prod.ext zq fm)⟩


end Quad

end NutInc
