module

public import Lemma029.Fibre

@[expose] public section

noncomputable section
open Classical Finset
namespace NutInc

variable {n : ℕ} {A B : Type} [Fintype A] [Fintype B]
variable (rule : Rule)
variable {R : Rel A} {S : Rel B} {r s : ℝ}

abbrev V (n : ℕ) (A B : Type) := (Fin n × A) ⊕ (Pair n × B)

def adj (rule : Rule) (R : Rel A) (S : Rel B) : Rel (V n A B)
  | .inl u,.inl v => times (clique (Fin n)) R u v
  | .inr u,.inr v => times rule.link S u v
  | .inl (i,_),.inr (e,_) | .inr (e,_),.inl (i,_) => i ∈ e.val

def graph (rule : Rule) (n : ℕ) (F : Good R r) (H : Good S s) : SimpleGraph (V n A B) where
  Adj := adj rule R S
  symm := by
    constructor
    rintro (⟨i,a⟩|⟨p,b⟩) (⟨j,c⟩|⟨q,d⟩) e
    · exact ⟨Ne.symm e.1,F.sym e.2⟩
    · exact e
    · exact e
    · exact ⟨rule.sym e.1,H.sym e.2⟩
  loopless := by
    constructor
    rintro (⟨i,a⟩|⟨p,b⟩) e
    · exact e.1 rfl
    · exact rule.loop p e.1

abbrev Aut (rule : Rule) (n : ℕ) (F : Good R r) (H : Good S s) := graph rule n F H ≃g graph rule n F H

def iso (F : Good R r) (H : Good S s) (p : Equiv.Perm (Fin n))
    (u : Equiv.Perm A) (v : Equiv.Perm B) (hu : preserves R u) (hv : preserves S v) :
    Aut rule n F H where
  toEquiv := Equiv.sumCongr (p.prodCongr u) ((pairPerm p).prodCongr v)
  map_rel_iff' := by
    rintro (⟨i,a⟩|⟨e,b⟩) (⟨j,c⟩|⟨f,d⟩)
    · exact and_congr (not_congr p.injective.eq_iff) (hu a c)
    · exact pairMem p f i
    · exact pairMem p e j
    · exact and_congr (rule.maps p e f) (hv b d)

def color : V n A B → Fin 2
  | .inl _ => 0
  | .inr _ => 1

theorem vertexTrans (F : Good R r) (H : Good S s) {x y : V n A B} (e : color x = color y) :
    ∃ f : Aut rule n F H, f x = y := by
  rcases x with ⟨i,a⟩|⟨p,b⟩ <;> rcases y with ⟨j,c⟩|⟨q,d⟩ <;> simp [color] at e
  · obtain ⟨u,h,g⟩ := F.trans a c
    refine ⟨iso rule F H (Equiv.swap i j) u (Equiv.refl B) h (fun _ _ => Iff.rfl),?_⟩
    exact congrArg Sum.inl (Prod.ext (Equiv.swap_apply_left _ _) g)
  · obtain ⟨u,h,g⟩ := H.trans b d
    obtain ⟨f,z⟩ := pairTrans p q
    refine ⟨iso rule F H f (Equiv.refl A) u (fun _ _ => Iff.rfl) h,?_⟩
    exact congrArg Sum.inr (Prod.ext z g)

theorem flagIso (F : Good R r) (H : Good S s) {i j : Fin n} {p q : Pair n} {a c : A} {b d : B}
    (x : i ∈ p.val) (y : j ∈ q.val) :
    ∃ f : Aut rule n F H, f (.inl (i,a)) = .inl (j,c) ∧ f (.inr (p,b)) = .inr (q,d) := by
  obtain ⟨w,wi,wp⟩ := flagTrans x y
  obtain ⟨u,h,g⟩ := F.trans a c
  obtain ⟨v,k,l⟩ := H.trans b d
  exact ⟨iso rule F H w u v h k,congrArg Sum.inl (Prod.ext wi g),congrArg Sum.inr (Prod.ext wp l)⟩

theorem dartTrans (F : Good R r) (H : Good S s) {x y u v : V n A B}
    (e : (graph rule n F H).Adj x y) (g : (graph rule n F H).Adj u v)
    (a : color x = color u) (b : color y = color v) :
    ∃ f : Aut rule n F H, f x = u ∧ f y = v := by
  rcases x with ⟨i,c⟩|⟨p,d⟩ <;> rcases y with ⟨j,l⟩|⟨q,m⟩ <;>
    rcases u with ⟨k,t⟩|⟨w,h⟩ <;> rcases v with ⟨z,o⟩|⟨r',s'⟩ <;> simp [color] at a b
  · change i ≠ j ∧ R c l at e
    change k ≠ z ∧ R t o at g
    obtain ⟨p,pi,pj⟩ := Nut19.perm_two e.1 g.1
    obtain ⟨f,hf,fc,fl⟩ := F.act e.2 g.2
    exact ⟨iso rule F H p f (Equiv.refl B) hf (fun _ _ => Iff.rfl),
      congrArg Sum.inl (Prod.ext pi fc),congrArg Sum.inl (Prod.ext pj fl)⟩
  · exact flagIso rule F H e g
  · obtain ⟨f,x,y⟩ := flagIso rule F H (i:=j) (j:=z) (a:=l) (c:=o) (b:=d) (d:=h) (p:=p) (q:=w) e g
    exact ⟨f,y,x⟩
  · change rule.link p q ∧ S d m at e
    change rule.link w r' ∧ S h s' at g
    obtain ⟨z,zp,zq⟩ := rule.lift e.1 g.1
    obtain ⟨f,hf,fd,fm⟩ := H.act e.2 g.2
    exact ⟨iso rule F H z (Equiv.refl A) f (fun _ _ => Iff.rfl) hf,
      congrArg Sum.inr (Prod.ext zp fd),congrArg Sum.inr (Prod.ext zq fm)⟩

end NutInc
