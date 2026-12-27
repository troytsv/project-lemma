module

public import Lemma038.StableTally

@[expose] public section

/-! The two possible orientations of a directly charged cycle and the
necessary conditions for a charged fork at a nonsingleton arrow. -/
namespace AbelianFour.Stability
open AbelianTriple
variable {G : Type*} [AddCommGroup G] {S T : Finset G} {y s a b c p q u v : G}

structure Edge (S T : Finset G) (y s a b c : G) : Prop where
  sole : Sole S T y a b
  cases : (Second S y (a-s) (b-s) (c-s) ∧ Fork S T (y+(a-b))) ∨
    Third S y (a-s) (b-s) (c-s)

structure Turn (S : Finset G) (y p q u v : G) : Prop where
  one : y+(p-q)+(p-u) ∈ S
  two : y+(p-q)+(u-v) ∈ S
  three : y+(p-q)+(v-q) ∈ S

lemma turn (h : Four T q p u v) (pay : C S T y p) (hit : y+(p-q) ∈ S) :
    Turn S y p q u v ∨ Turn S y p q v u := by
  obtain ⟨x,_,j,k,l,d,e,o,_,_,_,X,Y,Z,_⟩ := pay
  have eq := o.2.2 q h.ha h.ab.symm hit
  subst j
  subst x
  rcases h.cases k d.hc with r|r|r|r
  · exact (d.ac r.symm).elim
  · exact (d.bc r.symm).elim
  · subst k
    rcases h.cases l d.hd with t|t|t|t
    · exact (d.ad t.symm).elim
    · exact (d.bd t.symm).elim
    · exact (d.cd t.symm).elim
    · subst l
      exact .inl ⟨X,Y,Z⟩
  · subst k
    rcases h.cases l d.hd with t|t|t|t
    · exact (d.ad t.symm).elim
    · exact (d.bd t.symm).elim
    · subst l
      exact .inr ⟨X,Y,Z⟩
    · exact (d.cd t.symm).elim

lemma total_out (pay : C S T y p) : ∃ q ∈ T, Sole S T y p q := by
  obtain ⟨_,_,q,_,_,h,_,e,_⟩ := pay
  exact ⟨q,h.ha,e⟩

lemma no_pair (h : Four T q p u v) (pay : C S T y p) (hit : y+(p-q) ∈ S)
    (comp : y+(u-v) ∈ S) : False := by
  obtain ⟨_,_,j,k,l,d,_,o,_,kl,lk,_⟩ := pay
  have eq := o.2.2 q h.ha h.ab.symm hit
  subst j
  rcases d.cases u h.hc with r|r|r|r
  · exact h.ac r.symm
  · exact h.bc r.symm
  · subst k
    rcases d.cases v h.hd with t|t|t|t
    · exact h.ad t.symm
    · exact h.bd t.symm
    · exact h.cd t.symm
    · subst l
      exact kl comp
  · subst l
    rcases d.cases v h.hd with t|t|t|t
    · exact h.ad t.symm
    · exact h.bd t.symm
    · subst k
      exact lk comp
    · exact h.cd t.symm

lemma shared (h : Four T p q u v) (pay : C S T y p) (hit : y+(p-q) ∈ S)
    (other : y+(u-q) ∈ S) : False := by
  obtain ⟨_,_,d⟩ := pay
  exact DoubleIn.no_direct ⟨p,u,v,Fund.front h,hit,other⟩ h.hb h.ab hit d

lemma opposite (ap : Free S) (hy : y ∈ S) (ab : a ≠ b)
    (e : y+(a-b) ∈ S) (f : y+(b-a) ∈ S) : False :=
  Rows.forbidden ap e hy (Rows.step_ne y ab) f (by abel)

end AbelianFour.Stability
