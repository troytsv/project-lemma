import CAlarm
import CWatchOK
namespace Current

namespace Pins
noncomputable section
open Watch Bell

structure Ink where
  d : Role
  x : Nat
  live : Bool

abbrev Key := Role → Nat
def code (key : Key) (t : Tile) := key t.d
def compareAt (D : Order) (i j : Ink) :=
  (D i.x j.x ↔ j.d.ahead i.d.later=true) ∧ (D j.x i.x ↔ i.d.back j.d.prior=true)
def matchAt (P : Pos) (i : Ink) := Fan.present P i.x=i.live

def read (key : Key) (P : Pos) : List Ink → Nat → Nat
 | [],s => s
 | t::l,s => read key P l (pulse (key t.d) (Fan.present P t.x) s)

inductive Printed : List Tile → List Ink → Prop
| nil : Printed [] []
| skip {t x w m} : Printed w m → Printed (⟨t,branch,x⟩::w) m
| bit {t w m} {i : Ink} : i.d.site=true → Printed w m → Printed (⟨t,i.d,i.x⟩::w) (i::m)

variable {w : List Tile} {m l : List Ink} {x y t j : Nat} {i : Ink}
         {P : Pos} {D : Order} {key : Key}

theorem readApp : read key P (m++l) j=read key P l (read key P m j) := by
  induction m generalizing j with
  | nil => rfl
  | cons i m ih => rw [List.cons_append,read,read,ih]

theorem scanEntry (h : Printed w m) (k : key branch=0) :
    scan alarm (code key) (feed P) w j=read key P m j := by
  induction h generalizing j with
  | nil => rfl
  | skip v ih =>
    rw [scan,ih]
    simp only [alarm,code,k,idle]
  | bit d v ih =>
    rw [scan,ih,read]
    simp only [code,alarm,feed,d,↓reduceIte,Fan.present]

theorem found {u} (h : Printed w m) (e : u∈w) (b : u.d.site=true) :
    ∃ i∈m, u.d=i.d ∧ u.x=i.x := by
  induction h with
  | nil => contradiction
  | skip z ih =>
    rcases List.mem_cons.mp e with rfl|r
    · contradiction
    exact ih r
  | @bit t w m i d z ih =>
    rcases List.mem_cons.mp e with rfl|r
    · exact ⟨i,by simp,rfl,rfl⟩
    obtain ⟨v,g,n,q⟩ := ih r
    exact ⟨v,by simp [g],n,q⟩

theorem placed (h : Printed w m) (e : i∈m) : active w i.x := by
  induction h with
  | nil => contradiction
  | skip z ih =>
    obtain ⟨v,g,n,q⟩ := ih e
    exact ⟨v,by simp [g],n,q⟩
  | bit d z ih =>
    rcases List.mem_cons.mp e with rfl|r
    · exact ⟨_,List.mem_cons_self,d,rfl⟩
    obtain ⟨v,g,n,q⟩ := ih r
    exact ⟨v,by simp [g],n,q⟩

theorem inOrder (h : Printed w m) (o : List.Pairwise (compareAt D) m) :
    List.Pairwise (connected D) w := by
  induction h with
  | nil => simp
  | skip z ih =>
    exact List.pairwise_cons.mpr ⟨by simp [connected,branch],ih o⟩
  | bit d z ih =>
    rw [List.pairwise_cons] at o
    refine List.pairwise_cons.mpr ⟨?_,ih o.2⟩
    intro v g _ b
    obtain ⟨i,m,n,q⟩ := found z g b
    rw [n,q]
    exact o.1 i m

end
end Pins
end Current
