module

public import Proof.Bindings
public import Proof.GuardRail

@[expose] public section

namespace Thin.Fold

structure Flank (r m a : Int) (T : Door r) where
  z : Int
  x : Int
  b : Int
  c : Int
  fit : r+3≤m
  tight : m≤2*r
  low : 0≤a
  high : a≤1
  shape :
    (z=0 ∧ x=2*r ∧ b=0 ∧ c=2*r+1 ∧ T.p=a) ∨
    (z=m-1 ∧ x=m ∧ b=m ∧ c=m-2*r-1 ∧ T.p=(a+m)%2)

namespace Flank
variable {r m a : Int} {T : Door r} (S : Flank r m a T)

def land (i : Int) := min i (r-1)

def same := bind (fun i => T.main i=1)
  (fun i => (i,S.z)) (fun i => (i,S.x)) (fun i => (land (r:=r) i,S.b))
def prev := bind (fun i => T.back i=1)
  (fun i => (i-1,S.z)) (fun i => (i,S.x)) (fun i => (i-1,S.c))
def after := bind (fun i => T.next i=1)
  (fun i => (i+1,S.z)) (fun i => (i,S.x)) (fun i => (i,S.c))
def extra := bind (fun i => T.bend i=1)
  (fun i => (i,S.z)) (fun i => (i+1,S.z)) (fun i => (i,S.b))

def fasten := either S.same (either S.prev S.after)
def all := either S.fasten S.extra

theorem bounds :
    0≤S.z ∧ S.z<m ∧ m≤S.x ∧ S.x≤2*r ∧ S.x≠S.z ∧ S.b≠S.c := by
  have := S.fit
  have := S.tight
  have := S.shape
  omega

theorem rail {i : Int} (l : 0≤i) (h : i≤r) : Gnd r m a (i,S.z) := by
  have := S.bounds
  simp only [Gnd]
  omega

theorem outer {i : Int} (l : 0≤i) (h : i≤r) (p : i%2=T.p) : Gnd r m a (i,S.x) := by
  have := S.bounds
  have := S.shape
  have := S.low
  have := S.high
  simp only [Gnd]
  omega

theorem mainLeg {i k : Int} (l : k≤i) (h : i≤k+1) :
    Leg r a (i,S.z) (k,S.b) := by
  have := S.shape
  simp only [Leg,col]
  split <;> omega

theorem sideLeg {i k : Int} (l : k≤i) (h : i≤k+1) (p : i%2=T.p) :
    Leg r a (i,S.x) (k,S.b) ∧ Leg r a (i,S.x) (k,S.c) := by
  have := S.shape
  have := S.low
  have := S.high
  simp only [Leg,col]
  split <;> omega

theorem shadeLeg {i k : Int} (l : k≤i) (h : i≤k+1) (p : i%2≠T.p) :
    Leg r a (i,S.z) (k,S.c) := by
  have := S.shape
  have := S.low
  have := S.high
  simp only [Leg,col]
  split <;> omega

theorem base {i : Int} (l : 0≤i) (h : i<r) :
    Key r m (i,S.b) ∧ Key r m (i,S.c) := by
  have := S.fit
  have := S.shape
  simp only [Key]
  omega

theorem normal : Batch r m a (fun i => T.main i=1)
    (fun i => (i,S.z)) (fun i => (i,S.x)) (fun i => (land (r:=r) i,S.b)) := by
  constructor
  · intro i j h g eq
    have := T.main_ok h
    have := T.main_ok g
    have d := congrArg Prod.fst eq
    simp only [land] at d
    omega
  intro i hi
  obtain ⟨l,u,p,_⟩ := T.main_ok hi
  have := T.tall
  refine ⟨S.rail l u,S.outer l u p,fun e => S.bounds.2.2.2.2.1 (congrArg Prod.snd e.symm),
    (S.base ?_ ?_).1,S.mainLeg ?_ ?_,(S.sideLeg ?_ ?_ p).1⟩
  all_goals unfold land;omega

theorem before : Batch r m a (fun i => T.back i=1)
    (fun i => (i-1,S.z)) (fun i => (i,S.x)) (fun i => (i-1,S.c)) := by
  constructor
  · intro i j _ _ eq
    simp only [Prod.mk.injEq] at eq;omega
  intro i hi
  obtain ⟨l,u,p,_⟩ := T.back_ok hi
  refine ⟨S.rail ?_ ?_,S.outer (by omega) u p,?_,(S.base ?_ ?_).2,
    S.shadeLeg ?_ ?_ ?_,(S.sideLeg ?_ ?_ p).2⟩
  all_goals first | omega | simp only [Ne,Prod.mk.injEq];omega

theorem beyond : Batch r m a (fun i => T.next i=1)
    (fun i => (i+1,S.z)) (fun i => (i,S.x)) (fun i => (i,S.c)) := by
  constructor
  · exact fun _ _ _ _ eq => congrArg Prod.fst eq
  intro i hi
  obtain ⟨l,u,p,_⟩ := T.next_ok hi
  refine ⟨S.rail ?_ ?_,S.outer l (by omega) p,?_,(S.base l u).2,
    S.shadeLeg ?_ ?_ ?_,(S.sideLeg ?_ ?_ p).2⟩
  all_goals first | omega | simp only [Ne,Prod.mk.injEq];omega

theorem detours : Batch r m a (fun i => T.bend i=1)
    (fun i => (i,S.z)) (fun i => (i+1,S.z)) (fun i => (i,S.b)) := by
  constructor
  · exact fun _ _ _ _ eq => congrArg Prod.fst eq
  intro i hi
  obtain ⟨l,u,_⟩ := T.detour hi
  refine ⟨S.rail ?_ ?_,S.rail ?_ ?_,?_,(S.base ?_ ?_).1,S.mainLeg ?_ ?_,S.mainLeg ?_ ?_⟩
  all_goals first | omega | simp only [Ne,Prod.mk.injEq];omega

end Flank
end Thin.Fold
