import CWatch
import CFanUpdate
namespace Current

namespace Bell
open Interval Fan
noncomputable section
open Classical

def tri (s h w : Bool) : Nat := s.toNat + 2*h.toNat + 4*w.toNat
def pulse (op : Nat) (b : Bool) (s : Nat) : Nat :=
  if s=8 then 8
  else if op=3 then
    let m := if b then s ^^^ 4 else s
    if m=0 then 8 else m ^^^ 1
  else if b then s ^^^ op else s
def alarm : Watch.Monitor := ⟨pulse,fun s=>s==8⟩

theorem idle (b : Bool) (q : Nat) : pulse 0 b q=q := by
  by_cases t : q=8 <;> simp [pulse,t]

theorem cBit (s h w b : Bool) : pulse 1 b (tri s h w)=tri (s != b) h w := by
  cases s <;> cases h <;> cases w <;> cases b <;> decide

theorem xBit (s h w b : Bool) : pulse 2 b (tri s h w)=tri s (h != b) w := by
  cases s <;> cases h <;> cases w <;> cases b <;> decide

theorem wBit (s h w b : Bool) : pulse 3 b (tri s h w) =
    if (!s && !h && !(w != b)) then 8 else tri (!s) h (w != b) := by
  cases s <;> cases h <;> cases w <;> cases b <;> decide

def prev (a i : Nat) (P : Pos) := ∃ t, 1≤t ∧ t≤i ∧ witness a t P
def par (a i : Nat) (P : Pos) := decide (i%2 ≠ pop P (a-3) (a-1)%2)
def hx (a i : Nat) (P : Pos) := decide (pop P 0 i%2≠bit P (a-1))
def hw (a i : Nat) (P : Pos) := decide (pop P a (a+i)%2≠0)
def state (a i : Nat) (P : Pos) :=
  if prev a i P then 8 else tri (par a i P) (hx a i P) (hw a i P)

variable {a p i : Nat} {P : Pos}

theorem lit (a p : Nat) (P : Pos) : alarm.yes (state a p P)=true ↔
    EvenCut.earlier a (p+4) P := by
  have minimal : ∀ x y z, tri x y z≠8 := by
    intro x y z; cases x <;> cases y <;> cases z <;> decide
  have e : prev a p P ↔ EvenCut.earlier a (p+4) P := by
    simp only [prev,witness,EvenCut.earlier,Nat.add_le_add_iff_right]
  rw [← e]
  by_cases h : prev a p P <;> simp [alarm,state,h,minimal]

theorem init (h : 3≤a) (P : Pos) :
    pulse 2 (present P (a-3+2)) (pulse 1 (present P (a-3+1)) (pulse 1 (present P (a-3)) 0)) =
      state a 0 P := by
  have k : ¬prev a 0 P := by rintro ⟨j,g,v,_⟩; omega
  rw [show 0=tri false false false from rfl,cBit,cBit,xBit]
  have q : ((false != present P (a-3)) != present P (a-3+1))=par a 0 P := by
    apply Bool.eq_iff_iff.mpr
    rw [par,popPair P h]
    rcases digit P (a-3) with ⟨l,u⟩|⟨l,u⟩ <;>
      rcases digit P (a-3+1) with ⟨g,f⟩|⟨g,f⟩ <;> simp [l,g,present,u,f]
  have z : (false != present P (a-3+2))=hx a 0 P := by
    apply Bool.eq_iff_iff.mpr
    rw [hx,popSelf,show a-1=a-3+2 by omega]
    rcases digit P (a-3+2) with ⟨l,u⟩|⟨l,u⟩ <;> simp [l,present,u]
  change tri _ _ false = state a 0 P
  rw [state,ite_eq_right k,q,z]
  simp [hw,popSelf]

theorem next (a i : Nat) (P : Pos) :
    pulse 3 (present P (a+i)) (pulse 2 (present P i) (state a i P)) = state a (i+1) P := by
  have highs : (hx a i P != present P i)=hx a (i+1) P := by
    apply Bool.eq_iff_iff.mpr
    simp only [hx,popAdd _ (show 0≤i by omega),decide_eq_true_eq]
    exact xorCount decide_eq_true_iff (by rcases digit P (a-1) with u|u <;> omega)
  have lows : (hw a i P != present P (a+i))=hw a (i+1) P := by
    apply Bool.eq_iff_iff.mpr
    simp only [hw,←Nat.add_assoc,popAdd _ (show a≤a+i by omega),decide_eq_true_eq]
    exact xorCount decide_eq_true_iff (by decide)
  have seed : (!par a i P) = par a (i+1) P := by
    apply Bool.eq_iff_iff.mpr; simp [par]; omega
  have hit : (!par a i P && !hx a (i+1) P && !hw a (i+1) P)=true ↔ witness a (i+1) P := by
    simp [par,hx,hw,witness]; omega
  have follow : prev a (i+1) P ↔ prev a i P ∨ witness a (i+1) P := by
    constructor
    · rintro ⟨t,b,c,q⟩
      rcases Nat.eq_or_lt_of_le c with rfl|g
      · exact .inr q
      exact .inl ⟨_,b,by omega,q⟩
    rintro (⟨t,b,c,q⟩|q)
    · exact ⟨t,b,by omega,q⟩
    exact ⟨i+1,by omega,by omega,q⟩
  by_cases h : prev a i P
  · rw [state,state,ite_eq_left h,ite_eq_left (follow.mpr (.inl h))]
    simp [pulse]
  rw [state,state,ite_eq_right h,xBit,wBit,highs,lows]
  simp only [hit,follow,or_iff_right h]
  rw [seed]
end
end Bell

end Current
