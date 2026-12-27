module

public import Proof.ShellSum

@[expose] public section

namespace Thin.Fold

abbrev State := Dot → Bool

def change (s : State) (k j : Int) : State :=
  fun q => if q=(k,j) then !(s q) else s q

def flank (r m j : Int) := 1≤j ∧ j<m ∧ (j<m-r ∨ r<j)

def band (r m k j : Int) :=
  (2≤j ∧ j<m-r ∧ k=1+j%2) ∨ (2≤m-j ∧ m-j<m-r ∧ k=1+(m-j)%2)

namespace Design
variable {r m a k i j : Int} (D : Design r m a)

def fixedTurn (k j : Int) :=
  (k=0 ∧ D.T.cross j) ∨ (k=r-1 ∧ D.B.cross j) ∨
    (j=1 ∧ D.L.bend k=1) ∨ (j=m-1 ∧ D.R.bend k=1)

def freeTurn (k j : Int) :=
  band r m k j ∨ (2≤k ∧ k≤r-2 ∧
    ((j=1 ∧ D.L.bar k=1 ∧ D.L.bend k=0) ∨
      (j=m-1 ∧ D.R.bar k=1 ∧ D.R.bend k=0)))

def onAt (s : State) (k j : Int) :=
  D.fixedTurn k j ∨ (D.freeTurn k j ∧ s (k,j)=true)

instance (s : State) (k j : Int) : Decidable (D.onAt s k j) := by
  unfold onAt fixedTurn freeTurn band
  infer_instance

def ready (k j : Int) := flank r m j ∧ D.slot k (j-1) ∧ D.slot k j

theorem upperCross (h : D.T.cross j) : D.ready 0 j := by
  have := D.sizes
  have := D.T.edges
  have := D.B.edges
  unfold Cap.cross at h
  have l : j=1 → D.L.bar 0=1 := fun _ => D.L.topEnd (by have := D.topL;omega)
  have w : j=m-1 → D.R.bar 0=1 := fun _ => D.R.topEnd (by have := D.topR;omega)
  unfold ready flank slot Cap.hole
  refine ⟨?_,?_,?_⟩ <;> omega

theorem lowerCross (h : D.B.cross j) : D.ready (r-1) j := by
  have := D.sizes
  have := D.T.edges
  have := D.B.edges
  unfold Cap.cross at h
  have l : j=1 → D.L.bar (r-1)=1 := fun _ => D.L.bottomEnd (by have := D.botL;omega)
  have w : j=m-1 → D.R.bar (r-1)=1 := fun _ => D.R.bottomEnd (by have := D.botR;omega)
  unfold ready flank slot Cap.hole
  refine ⟨?_,?_,?_⟩ <;> omega

theorem second (lo : 1≤k) (hi : k≤r-2) : D.slot k 1 ∧ D.slot k (m-2) := by
  have := D.sizes
  have := D.T.edges
  have := D.B.edges
  unfold slot Cap.hole
  constructor <;> omega

theorem leftReady (lo : 1≤k) (hi : k≤r-2) (v : D.L.bar k=1) : D.ready k 1 := by
  have := D.sizes
  exact ⟨by unfold flank;omega,(D.border (by omega) (by omega)).mpr v,(D.second lo hi).1⟩

theorem rightReady (lo : 1≤k) (hi : k≤r-2) (v : D.R.bar k=1) : D.ready k (m-1) := by
  have := D.sizes
  refine ⟨by unfold flank;omega,?_,(D.farBorder (by omega) (by omega)).mpr v⟩
  rw [show m-1-1=m-2 by omega];exact (D.second lo hi).2

theorem groups (e : band r m k j) : D.ready k j := by
  have := D.sizes
  have := D.extra
  have := D.T.close
  have := D.B.gap
  have := D.B.close
  unfold band at e
  unfold ready flank
  refine ⟨by omega,(D.innerSlot (by omega) (by omega) (by omega) (by omega)).mpr ?_,
    (D.innerSlot (by omega) (by omega) (by omega) (by omega)).mpr ?_⟩
  all_goals unfold Cap.hole;omega

theorem compulsory (e : D.fixedTurn k j) : D.ready k j := by
  rcases e with ⟨rfl,t⟩|⟨rfl,t⟩|⟨rfl,t⟩|⟨rfl,t⟩
  · exact D.upperCross t
  · exact D.lowerCross t
  · obtain ⟨l,b,h,_⟩ := D.L.detour t
    exact D.leftReady (by omega) b h
  obtain ⟨l,b,h,_⟩ := D.R.detour t
  exact D.rightReady (by omega) b h

theorem option (e : D.freeTurn k j) : D.ready k j := by
  rcases e with b | ⟨l,h,b⟩
  · exact D.groups b
  rcases b with ⟨rfl,t,_⟩|⟨rfl,t,_⟩
  · exact D.leftReady (by omega) h t
  exact D.rightReady (by omega) h t

theorem enabled {s : State} (e : D.onAt s k j) : D.ready k j :=
  e.elim (fun g => D.compulsory g) (fun g => D.option g.1)

theorem clear (e : D.freeTurn k j) : ¬D.fixedTurn k j := by
  have := D.sizes
  unfold freeTurn band at e
  unfold fixedTurn; omega

theorem spread {s : State} (e : D.onAt s k i) (f : D.onAt s k j) : i+1≠j := by
  have := D.sizes
  have tl : D.L.bend k=1 → (2≤k ∧ k≤r-2) :=
    fun h => ⟨(D.L.detour h).1,(D.L.detour h).2.1⟩
  have tr : D.R.bend k=1 → (2≤k ∧ k≤r-2) :=
    fun h => ⟨(D.R.detour h).1,(D.R.detour h).2.1⟩
  have t : D.T.cross i → D.T.cross j → i+1≠j := D.T.separated
  have b : D.B.cross i → D.B.cross j → i+1≠j := D.B.separated
  unfold onAt fixedTurn freeTurn band at e f
  rcases e with (c|c|c|c)|⟨c,_⟩ <;>
    rcases f with (d|d|d|d)|⟨d,_⟩
  all_goals first | exact t c.2 d.2 | exact b c.2 d.2 | omega

theorem toggle {s : State} (e : D.freeTurn k j) :
    D.onAt (change s k j) k j ↔ ¬D.onAt s k j := by
  simp [onAt,D.clear e,e,change]

theorem elsewhere {s : State} {l z : Int} (ne : (l,z)≠(k,j)) :
    D.onAt (change s k j) l z ↔ D.onAt s l z := by simp [onAt,change,ne]

end Design
end Thin.Fold
