import CHookWord
namespace Current.Hook
open Interval
noncomputable section
variable {a c p i j k n q u v w x y z h b : Nat} {P Q : Pos}
open Watch Bell

def opW (t : Nat) := code ⟨t,tagW,0⟩
theorem op12 : opW A12 = 3 := by decide +kernel
theorem op16 : opW A16 = 3 := by decide +kernel
theorem op20 : opW A20 = 3 := by decide +kernel
theorem op25 : opW A25 = 3 := by decide +kernel
theorem op29 : opW A29 = 3 := by decide +kernel
theorem op34 : opW A34 = 3 := by decide +kernel
theorem op38 : opW A38 = 3 := by decide +kernel
theorem op43 : opW A43 = 3 := by decide +kernel
theorem op47 : opW A47 = 3 := by decide +kernel
theorem op51 : opW A51 = 3 := by decide +kernel

abbrev runB (P : Pos) := Watch.scan alarm code (feed P)

theorem joinB {m l : List Tile} :
    runB P (m++l) j=runB P l (runB P m j) := scanAppend

theorem forkStep {l} :
    runB P (⟨v,branch,x⟩::l) j=runB P l j := by
  rw [runB,Watch.scan]
  change runB P l (pulse 0 _ j)=_
  rw [idle]

theorem colStep {t₀ t₁ t₂ t₃} (k : opW t₁=3) :
    runB P (col a p i t₀ t₁ t₂ t₃) (state a i P)=state a (i+1) P := by
  change pulse 0 _ (pulse 0 _ (pulse (opW t₁) (Fan.present P (a+i))
    (pulse 2 (Fan.present P i) (state a i P)))) = _
  rw [idle,idle,k,Bell.next]

theorem headStart (P : Pos) (l : 3≤a) : runB P (init a p) 0=state a 0 P := by
  have o0 (x : Nat) : code ⟨A0,tagQ,x⟩=0 := by change code ⟨A0,tagQ,0⟩=_; decide +kernel
  have o1 (x : Nat) : code ⟨A1,tagS,x⟩=0 := by change code ⟨A1,tagS,0⟩=_; decide +kernel
  have o2 (x : Nat) : code ⟨A2,tagO,x⟩=0 := by change code ⟨A2,tagO,0⟩=_; decide +kernel
  have o3 (x : Nat) : code ⟨A3,tagD,x⟩=0 := by change code ⟨A3,tagD,0⟩=_; decide +kernel
  have o4 (x : Nat) : code ⟨A4,tagH,x⟩=0 := by change code ⟨A4,tagH,0⟩=_; decide +kernel
  have o5 (x : Nat) : code ⟨A5,tagK,x⟩=0 := by change code ⟨A5,tagK,0⟩=_; decide +kernel
  have o6 (x : Nat) : code ⟨A6,tagW,x⟩=1 := by change code ⟨A6,tagW,0⟩=_; decide +kernel
  have o7 (x : Nat) : code ⟨A7,tagW,x⟩=1 := by change code ⟨A7,tagW,0⟩=_; decide +kernel
  have o8 (x : Nat) : code ⟨A8,tagW,x⟩=2 := by change code ⟨A8,tagW,0⟩=_; decide +kernel
  have o9 (x : Nat) : code ⟨A9,tagE,x⟩=0 := by change code ⟨A9,tagE,0⟩=_; decide +kernel
  have o10 (x : Nat) : code ⟨A10,tagR,x⟩=0 := by change code ⟨A10,tagR,0⟩=_; decide +kernel
  simp only [runB,init,scan,alarm,o0,o1,o2,o3,o4,o5,o6,o7,o8,o9,o10,idle]
  exact Bell.init l P

theorem headB (P : Pos) (l : 3≤a) : runB P (first a p) 0=state a 3 P := by
  unfold first
  rw [joinB,joinB,joinB,headStart P l,
    colStep op12,colStep op16,colStep op20]

theorem pairB (P : Pos) :
    runB P (block a p i) (state a i P) = state a (i+2) P := by
  unfold block
  split
  · rw [joinB,colStep op25,colStep op29]
  split
  · rw [joinB,colStep op34,colStep op38]
  rw [joinB,colStep op43,colStep op47]

theorem tailB (P : Pos) :
    runB P (tail a p i) (state a i P) = state a (i+1) P := by
  change pulse 0 _ (pulse 0 _ (pulse 0 _ (pulse (opW A51) (Fan.present P (a+i))
    (pulse 2 (Fan.present P i) (state a i P))))) = _
  rw [idle,idle,idle,op51,Bell.next]

theorem restB (P : Pos) (q : i+2*n+1=p) :
    runB P (rest a p i n) (state a i P) = state a p P := by
  induction n generalizing i with
  | zero =>
    rw [rest,forkStep,tailB,show i+1=p by omega]
  | succ n ih =>
    rw [rest,forkStep]
    rw [joinB,pairB]
    exact ih (i:=i+2) (by omega)

theorem alarmEq (q : p=4+2*n) (l : 3≤a) :
    alarm.yes (runB P (word a p n) 0)=true ↔ EvenCut.earlier a (p+4) P := by
  unfold word
  rw [joinB,headB P l,restB P (show 3+2*n+1=p by omega),lit]
#print axioms alarmEq

end
end Current.Hook


