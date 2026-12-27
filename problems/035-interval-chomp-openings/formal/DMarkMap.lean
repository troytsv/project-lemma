import DMarkStep
import CUnion
namespace Current.Lens
open Interval Watch
noncomputable section
variable {i j k n q u v w x y z h b g r : Nat} {P Q : Pos}

structure Table where
  mix : Rows
  view : Rows
  n : Nat
  pack : Nat

structure State where
  pos : Nat
  ban : Nat
  need : Nat
  hit : Nat
  odd : Bool
  front : Nat
  old : Nat

def Table.atIx (p : Table) (i : Nat) : State :=
  let v := (p.pack >>> (112*i)) &&& 5192296858534827628530496329220095
  ⟨read16 v 0,read16 v 1,read16 v 2,read16 v 3,read16 v 4==1,read16 v 5,read16 v 6⟩

def mem (p : Table) (g : State) := ∃ i, i<p.n ∧ p.atIx i=g

def viewed (p : Table) (i : Nat) (o : Bool) (u v : Nat) :=
  i<p.view.size && eq3 (p.view.line i) o.toNat u v

def align (a : Action) (f : Nat) (s l r : Table) (j : Nat) :=
  each (fun i =>
    let row := s.view.line i
    let m := j >>> (32*i)
    let o := read16 row 0
    let get (b : Bool) := viewed (if b then r else l) (read16 m b.toNat)
       (o==1) (a.shift b 2 (read16 row 1)) (hop f b (read16 row 2))
    o≤1 && get false && get true) s.view.size

def Aligned (a : Action) (f : Nat) (s l r : Table) :=
  ∀ i o u v, viewed s i o u v=true → ∀ b, ∃ j, viewed (if b then r else l) j o
    (a.shift b 2 u) (hop f b v)=true

variable {p l r : Table} {a : Action} {t e f : Nat}

theorem aligned (h : align a f p l r j=true) : Aligned a f p l r := by
  intro i o u v g b
  unfold viewed at g
  simp only [Bool.and_eq_true,decide_eq_true_eq,eq3,beq_iff_eq] at g
  have v₁ := fromEach h g.1
  simp only [Bool.and_eq_true,g.2.1.1,g.2.1.2,g.2.2] at v₁
  have j : (o.toNat==1)=o := by cases o <;> rfl
  rw [j] at v₁
  cases b
  · exact ⟨_,v₁.1.2⟩
  exact ⟨_,v₁.2⟩

def closing (p : Table) (t : Nat) :=
  each (fun i => let w := p.mix.line i
        ((read16 w 2==1)==((read16 w 0==1)||(read16 w 1==1)))) p.mix.size &&
  each (fun i => let w := p.view.line i
        ((read16 w 2==1)==(hop t (read16 w 0==1) (read16 w 1)==1))) p.view.size &&
  each (fun i => let g := p.atIx i
        ((g.pos==1)==((g.hit==8)||(g.old==1)))) p.n

theorem sumLast (h : closing p t=true) (e : sumRel p.mix i x y z=true) :
    z=1 ↔ x=1 ∨ y=1 := by
  unfold sumRel at e;split at e
  · next w =>
      simp only [closing,Bool.and_eq_true] at h
      have v := fromEach h.1.1 w
      simp only [eq3,Bool.and_eq_true,beq_iff_eq] at e
      rw [←e.1.1,←e.1.2,←e.2]
      exact Iff.trans beq_iff_eq.symm (by rw [beq_iff_eq.mp v,Bool.or_eq_true,beq_iff_eq,beq_iff_eq])
  simp only [Bool.and_eq_true,Bool.or_eq_true,beq_iff_eq] at e;omega

theorem viewLast {o : Bool} (h : closing p t=true) (e : viewed p i o x y=true) :
    y=1 ↔ hop t o x=1 := by
  simp only [viewed,eq3,Bool.and_eq_true,decide_eq_true_eq,beq_iff_eq] at e
  simp only [closing,Bool.and_eq_true] at h
  have v := fromEach h.1.2 e.1
  have j : (o.toNat==1)=o := by cases o <;> rfl
  rw [e.2.1.1,e.2.1.2,e.2.2,j] at v
  exact Iff.trans beq_iff_eq.symm (by rw [beq_iff_eq.mp v,beq_iff_eq])

end
end Current.Lens

