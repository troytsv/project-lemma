module

public import Lemma038.StableCycle

@[expose] public section

/-! At a full recipient there is only one possible payment for a cycle. -/
namespace AbelianFour.Stability
variable {G : Type*} [AddCommGroup G] {S T : Finset G} {x y w p q k l r : G}

def DoubleIn (S T : Finset G) (y p : G) : Prop :=
  ∃ k l q, Four T p k l q ∧ y+(k-p) ∈ S ∧ y+(l-p) ∈ S

theorem DoubleIn.block (two : DoubleIn S T y p) (one : OnlyIn S T y r p) : False := by
  obtain ⟨i,j,d,h,a,b⟩ := two
  exact h.bc ((one i h.hb h.ab.symm a).trans (one j h.hc h.ac.symm b).symm)

theorem DoubleIn.no_direct (two : DoubleIn S T y p) (hp : p ∈ T)
    (rp : r ≠ p) (edge : y+(r-p) ∈ S) (d : Direct S T y r w) : False := by
  obtain ⟨u,_,_,_,_,sole,uniq,_⟩ := d
  have e := sole.2.2 p hp rp edge
  subst u
  exact two.block uniq

theorem Direct.same (a : Direct S T y p x) (b : Direct S T y p w) : x=w := by
  obtain ⟨q,_,_,_,eq,sole,_⟩ := a
  obtain ⟨u,_,_,h,e,out,_⟩ := b
  rw [eq,e,sole.2.2 u h.ha out.1 out.2.1]

private lemma force_pair (full : Full S T y) (h : Four T q p k l)
    (only : OnlyIn S T y p q) (kl : y+(k-l) ∉ S) (lk : y+(l-k) ∉ S) :
    y+(k-p) ∈ S ∧ y+(l-p) ∈ S := by
  constructor
  · obtain ⟨r,hr,kr,v⟩ := full k h.hc
    rcases h.cases r hr with e|e|e|e <;> subst r
    · exact (h.bc.symm (only k h.hc h.ac.symm v)).elim
    · exact v
    · exact (kr rfl).elim
    · exact (kl v).elim
  · obtain ⟨r,hr,lr,v⟩ := full l h.hd
    rcases h.cases r hr with e|e|e|e <;> subst r
    · exact (h.bd.symm (only l h.hd h.ad.symm v)).elim
    · exact v
    · exact (lk v).elim
    · exact (lr rfl).elim

theorem Direct.incoming (a : Direct S T y p x) (full : Full S T y) :
    DoubleIn S T y p := by
  obtain ⟨q,k,l,h,_,_,one,kl,lk,_⟩ := a
  exact ⟨k,l,q,h.rot,force_pair full h one kl lk⟩

theorem Direct.full_same (a : Direct S T y p x) (b : Direct S T y r w)
    (full : Full S T y) : x=w := by
  have two := a.incoming full
  have tw' := b.incoming full
  obtain ⟨q,k,l,h,_,_,one,kl,lk,_⟩ := id a
  have pair := force_pair full h one kl lk
  obtain ⟨_,_,_,h',_⟩ := id tw'
  rcases h.cases r h'.ha with e|e|e|e <;> subst r
  · exact (tw'.block one).elim
  · exact a.same b
  · exact (two.no_direct h.hb h.bc.symm pair.1 b).elim
  · exact (two.no_direct h.hb h.bd.symm pair.2 b).elim

end AbelianFour.Stability
