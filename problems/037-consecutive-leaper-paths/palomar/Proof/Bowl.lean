module

public import Proof.Design

@[expose] public section

namespace Thin.Fold

/-- Distances from one of the two extreme levels. Auxiliary layers
    sit between levels, so the reflected layer uses r-1, not r. -/
def face (r : Int) (s : Bool) (k : Int) := if s then r-k else k
def between (s : Bool) (k : Int) := if s then k-1 else k

namespace Cap
variable {r m i j d : Int} (C : Cap r m)

def hole (d i : Int) : Prop := C.l+d<i ∧ i<C.h-d

def turn (d j : Int) : Prop :=
  0≤d ∧ 1≤j ∧ j<m ∧
    ((C.l+d<j ∧ j≤C.h-d) ∨ (d=0 ∧ j%2=C.h%2))

def cross (j : Int) : Prop := 1≤j ∧ j<m ∧
  (j≤C.l ∨ C.h<j) ∧ j%2=C.l%2

instance (d i : Int) : Decidable (C.hole d i) := by unfold hole;infer_instance
instance (d j : Int) : Decidable (C.turn d j) := by unfold turn;infer_instance
instance (j : Int) : Decidable (C.cross j) := by unfold cross;infer_instance

def size (d i : Int) := bit (C.turn d i) + bit (C.turn d (i+1))

theorem edges : 0≤C.l ∧ C.l<m-r ∧ r≤C.h ∧ C.h≤m-2 ∧ (C.h-C.l)%2=1 :=
  ⟨C.low,C.endL,C.endR,C.high,C.odd⟩

theorem deep (lo : r+3≤m) (hi : m≤2*r) (h : C.turn d j) :
    0≤d ∧ d<r ∧ 2*d<C.h-C.l ∧ 1≤j ∧ j<m := by
  have := C.edges
  have := C.gap
  unfold turn at h
  omega

theorem leftSide (lo : r+3≤m) (hi : m≤2*r) (hd : 0≤d) :
    C.size d 0=(if d=0 then 1-C.l%2 else 0) := by
  have := C.edges
  unfold size bit turn
  split <;> split <;> split <;> omega

theorem rightSide (lo : r+3≤m) (hi : m≤2*r) (hd : 0≤d) :
    C.size d (m-1)=(if d=0 then 1-(m-1-C.h)%2 else 0) := by
  have := C.edges
  unfold size bit turn
  split <;> split <;> split <;> omega

theorem top (hi : m≤2*r) (l : 1≤i) (h : i≤m-2) :
    C.size 0 i=1+bit (C.hole 0 i) := by
  have := C.edges
  unfold size bit turn hole
  split <;> split <;> split <;> omega

theorem below (l : 1≤i) (h : i≤m-2) (hd : 0<d) :
    C.size d i=bit (C.hole (d-1) i) + bit (C.hole d i) := by
  have := C.edges
  unfold size bit turn hole
  split <;> split <;> split <;> split <;> omega

def enabled (s : Bool) (z : Dot) := C.turn (face r s z.1) z.2
def links (s : Bool) := bind (C.enabled s)
  (fun z => (z.1,z.2-1)) (fun z => z) (fun z => (between s z.1,z.2))

theorem batch (a : Int) (lo : r+3≤m) (hi : m≤2*r) (s : Bool) :
    Batch r m a (C.enabled s)
      (fun z => (z.1,z.2-1)) (fun z => z) (fun z => (between s z.1,z.2)) := by
  constructor
  · rintro ⟨x,y⟩ ⟨u,v⟩ _ _ e
    simp only [between,Prod.mk.injEq] at e ⊢
    cases s <;> simp at e <;> omega
  rintro ⟨i,j⟩ h
  have b := C.deep lo hi h
  simp only [face] at b
  cases s <;> simp [between,Key,Gnd,Leg,col] at b ⊢
  all_goals split <;> split <;> omega

theorem pins (a : Int) (lo : r+3≤m) (hi : m≤2*r) (s : Bool) (k i : Int) :
    Tally (C.links s (k,i)) (C.size (face r s k) i) := by
  apply (C.batch a lo hi s).count
  let d := face r s k
  have A := Tally.flag (P:=fun z : Dot => C.turn d i ∧ z=(k,i))
    (B:=C.turn d i) (k,i) (fun _ => Iff.rfl)
  have B := Tally.flag (P:=fun z : Dot => C.turn d (i+1) ∧ z=(k,i+1))
    (B:=C.turn d (i+1)) (k,i+1) (fun _ => Iff.rfl)
  apply (A.add B (by
    rintro z ⟨_,rfl⟩ ⟨_,h⟩
    simp only [Prod.mk.injEq] at h;omega)).eqv _ rfl
  intro z
  constructor
  · rintro (⟨q,rfl⟩|⟨q,rfl⟩)
    · exact ⟨q,.inr rfl⟩
    exact ⟨q,.inl (by simp)⟩
  rintro ⟨q,b|b⟩
  · have e : z=(k,i+1) := by
      simp only [Prod.mk.injEq] at b
      exact Prod.ext b.1.symm (by omega)
    subst z; exact .inr ⟨q,rfl⟩
  subst z; exact .inl ⟨q,rfl⟩

end Cap
end Thin.Fold
