module

public import Lemma034.FourSeed

@[expose] public section

namespace Chomp.Marks4
open Numbers Series Fan Exchange Box Spikes Actual Fence Band
variable {R A B E U : Pool} {d h N x y i j k a b p q r t z n w : Nat}
variable {P : Bool → Pool} {l : List Nat} {f v : Nat → Nat}

def col (R : Pool) (x : Nat) (l : List Nat) (p : Nat) : Pool :=
  fun y => R y ∧ current R x l (p+y)

def last (R : Pool) (d x : Nat) (l : List Nat) (p : Nat) : Pool :=
  fun i => current R x l i ∧ d+p≤i

def extra (R : Pool) (d k x : Nat) (l : List Nat) (p : Nat) : Pool :=
  fun y => opened R d k y ∧ current R x l (p+y)

theorem decompose (full : ∀ i, d≤i → R i) (le : p≤h) :
    num d (col R x l p) + num (d+h) (last R d x l p) =
    num (d+h) (meet R x l p) := by
  let A := fun y => col R x l p y ∧ y<d
  have eq : num (d+h) (shift p A) = num d (col R x l p) := by
    have e : num d A = num d (col R x l p) :=
      counted fun _ v => ⟨And.left,fun t => ⟨t,v⟩⟩
    rw [← e]
    exact shift_count (by omega : p+d≤d+h) (fun _ _ => Iff.rfl) (fun _ t => t.2)
  rw [← eq]
  apply Garden.add2
  · rintro i ⟨y,⟨_,a⟩,z⟩ ⟨_,b⟩
    omega
  intro i
  constructor
  · rintro ⟨t,y,g,rfl⟩
    by_cases r : y<d
    · exact .inl ⟨_,⟨⟨g,t⟩,r⟩,rfl⟩
    exact .inr ⟨t,by omega⟩
  rintro (⟨y,⟨⟨g,t⟩,_⟩,rfl⟩|⟨t,b⟩)
  · exact ⟨t,y,g,rfl⟩
  exact ⟨t,i-p,full _ (by omega),by omega⟩

theorem gain (n : ¬R k) (u : k<d) (e : current R x l (p+k)) :
    num d (extra R d k x l p)=num d (col R x l p)+1 := by
  apply take_one u ⟨⟨u,.inr rfl⟩,e⟩
  intro y r
  exact ⟨fun t => ⟨⟨⟨r,.inl t.1⟩,t.2⟩,fun j => n (j ▸ t.1)⟩,fun t =>
    ⟨t.1.1.2.resolve_right t.2,t.1.2⟩⟩

theorem noGain (e : ¬current R x l (p+k)) :
    num d (extra R d k x l p)=num d (col R x l p) := by
  apply counted
  intro y r
  exact ⟨fun t => ⟨t.1.2.resolve_right (fun j => e (j ▸ t.2)),t.2⟩,
    fun t => ⟨⟨r,.inl t.1⟩,t.2⟩⟩
end Chomp.Marks4
