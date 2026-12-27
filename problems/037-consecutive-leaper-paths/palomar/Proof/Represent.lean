module

public import Proof.Channels
public import Proof.Alternating

@[expose] public section
namespace Thin.Fold
open Site

def name (r a : Int) : Place → Site
  | .inl p => mark p.1.toNat (col r a p).toNat
  | .inr q => aux q.1.toNat (r+q.2).toNat

def read (r : Int) : Site → Place
  | mark i x => .inl (i, if (x:Int) ≤ 2*r then x else (x:Int)-2*r-1)
  | aux l y => .inr (l,(y:Int)-r)

variable {r m a : Int} {p q : Dot} {F : Wire}

structure Room (r m a : Int) : Prop where
  pos : 0<r
  low : 0<m
  high : m≤2*r
  light : 0≤a
  shade : a≤1

namespace Room
variable (h : Room r m a)
include h

theorem print (hp : Gnd r m a p) :
    Fits a.toNat 0 (2*r+1+m).toNat r.toNat (name r a (.inl p)) ∧
      read r (name r a (.inl p))=.inl p := by
  obtain ⟨_,_,_,_,_⟩ := h
  rcases p with ⟨i,x⟩
  simp only [Gnd] at hp
  simp only [name,col,Fits,read,Sum.inl.injEq,Prod.mk.injEq]
  split <;> split <;> omega

omit h in
theorem key (hq : Key r m q) :
    Fits a.toNat 0 (2*r+1+m).toNat r.toNat (name r a (.inr q)) ∧
      read r (name r a (.inr q))=.inr q := by
  rcases q with ⟨i,x⟩
  simp only [Key] at hq
  simp only [name,Fits,read,Sum.inr.injEq,Prod.mk.injEq]
  omega

theorem recovery {u : Place} (f : Span r m a F) (hu : Node (Gnd r m a) F u) :
    Fits a.toNat 0 (2*r+1+m).toNat r.toNat (name r a u) ∧ read r (name r a u)=u := by
  cases u
  · exact h.print hu
  obtain ⟨_,e⟩ := hu
  exact key (f.good e).2.1

omit h in
theorem nearKey (hp : Gnd r m a p) (k : Key r m q) (d : Leg r a p q) :
    Near r.toNat (name r a (.inl p)) (name r a (.inr q)) := by
  have z : 0≤col r a p := by
    unfold col; unfold Gnd at hp; split <;> omega
  unfold Leg at d
  unfold Gnd at hp
  unfold Key at k
  simp only [name,Near,Reach]
  omega

omit h in
theorem step {x y : Place} (f : Span r m a F) (e : Step F x y) :
    Near r.toNat (name r a x) (name r a y) := by
  rcases x with p|q <;> rcases y with t|v
  · exact False.elim e
  · exact nearKey (f.good e).1 (f.good e).2.1 (f.good e).2.2
  · exact near_symm (nearKey (f.good e).1 (f.good e).2.1 (f.good e).2.2)
  exact False.elim e

theorem lifts (i x : Nat) (hi : i≤r.toNat) (hx : x<(2*r+1+m).toNat) (hp : (i+x)%2=a.toNat) :
    ∃ p, Gnd r m a p ∧ name r a (.inl p) = mark i x := by
  obtain ⟨_,_,_,_,_⟩ := h
  by_cases top : (x:Int)≤2*r
  · refine ⟨(i,x),?_,?_⟩
    · simp only [Gnd]; omega
    simp only [name,col,mark.injEq,ite_eq_left (show ((i:Int)+x)%2=a by omega)]
    omega
  refine ⟨(i,(x:Int)-2*r-1),?_,?_⟩
  · simp only [Gnd]; omega
  simp only [name,col,mark.injEq,ite_eq_right (show ¬((i:Int)+(x-2*r-1))%2=a by omega)]
  omega

end Room
end Thin.Fold
