module

public import Answer

@[expose] public section


namespace Choices
open Zebra
abbrev V := Cell 7 40
abbrev Bits := Fin 30 → Bool

def base (i : Fin 240) : V :=
  (#[(1, 0), (4, 2), (6, 5), (4, 8), (6, 11), (4, 14), (6, 17), (4, 20), (6, 23), (4, 26), (6, 29), (4, 32), (6, 35), (4, 38), (1, 36), (3, 33), (1, 30), (3, 27), (1, 24), (3, 21), (1, 18), (3, 15), (1, 12), (3, 9), (1, 6), (3, 3), (6, 1), (4, 4), (6, 7), (4, 10), (6, 13), (4, 16), (6, 19), (4, 22), (6, 25), (4, 28), (6, 31), (4, 34), (6, 37), (3, 39), (5, 36), (2, 38), (0, 35), (2, 32), (0, 29), (2, 26), (0, 23), (2, 20), (0, 17), (2, 14), (0, 11), (2, 8), (0, 5), (2, 2), (5, 4), (3, 1), (1, 4), (3, 7), (1, 10), (3, 13), (1, 16), (3, 19), (1, 22), (3, 25), (1, 28), (3, 31), (1, 34), (3, 37), (6, 39), (4, 36), (6, 33), (4, 30), (6, 27), (4, 24), (6, 21), (4, 18), (6, 15), (4, 12), (6, 9), (4, 6), (6, 3), (4, 0), (1, 2), (3, 5), (1, 8), (3, 11), (1, 14), (3, 17), (1, 20), (3, 23), (1, 26), (3, 29), (1, 32), (3, 35), (0, 37), (2, 34), (0, 31), (2, 28), (0, 25), (2, 22), (0, 19), (2, 16), (0, 13), (2, 10), (0, 7), (2, 4), (5, 2), (2, 0), (0, 3), (2, 6), (0, 9), (2, 12), (0, 15), (2, 18), (0, 21), (2, 24), (0, 27), (2, 30), (0, 33), (2, 36), (4, 39), (1, 37), (3, 34), (1, 31), (3, 28), (1, 25), (3, 22), (1, 19), (3, 16), (1, 13), (3, 10), (1, 7), (3, 4), (6, 2), (4, 5), (6, 8), (4, 11), (6, 14), (4, 17), (6, 20), (4, 23), (6, 26), (4, 29), (6, 32), (4, 35), (6, 38), (3, 36), (1, 33), (3, 30), (1, 27), (3, 24), (1, 21), (3, 18), (1, 15), (3, 12), (1, 9), (3, 6), (1, 3), (4, 1), (6, 4), (4, 7), (6, 10), (4, 13), (6, 16), (4, 19), (6, 22), (4, 25), (6, 28), (4, 31), (6, 34), (4, 37), (1, 35), (3, 32), (1, 29), (3, 26), (1, 23), (3, 20), (1, 17), (3, 14), (1, 11), (3, 8), (1, 5), (3, 2), (6, 0), (4, 3), (6, 6), (4, 9), (6, 12), (4, 15), (6, 18), (4, 21), (6, 24), (4, 27), (6, 30), (4, 33), (6, 36), (3, 38), (5, 35), (2, 37), (0, 34), (2, 31), (0, 28), (2, 25), (0, 22), (2, 19), (0, 16), (2, 13), (0, 10), (2, 7), (0, 4), (2, 1), (5, 3), (3, 0), (0, 2), (2, 5), (0, 8), (2, 11), (0, 14), (2, 17), (0, 20), (2, 23), (0, 26), (2, 29), (0, 32), (2, 35), (5, 37), (2, 39), (0, 36), (2, 33), (0, 30), (2, 27), (0, 24), (2, 21), (0, 18), (2, 15), (0, 12), (2, 9), (0, 6), (2, 3), (5, 1)] : Array V)[i.val]?.getD (0,0)
def pos (x : V) : Fin 240 :=
  (#[0, 0, 213, 108, 209, 52, 237, 104, 215, 110, 207, 50, 235, 102, 217, 112, 205, 48, 233, 100, 219, 114, 203, 46, 231, 98, 221, 116, 201, 44, 229, 96, 223, 118, 199, 42, 227, 94, 0, 0, 0, 0, 82, 157, 56, 181, 24, 131, 84, 155, 58, 179, 22, 129, 86, 153, 60, 177, 20, 127, 88, 151, 62, 175, 18, 125, 90, 149, 64, 173, 16, 123, 92, 147, 66, 171, 14, 121, 0, 0, 107, 210, 53, 238, 105, 214, 109, 208, 51, 236, 103, 216, 111, 206, 49, 234, 101, 218, 113, 204, 47, 232, 99, 220, 115, 202, 45, 230, 97, 222, 117, 200, 43, 228, 95, 224, 119, 198, 41, 226, 212, 55, 182, 25, 132, 83, 156, 57, 180, 23, 130, 85, 154, 59, 178, 21, 128, 87, 152, 61, 176, 19, 126, 89, 150, 63, 174, 17, 124, 91, 148, 65, 172, 15, 122, 93, 146, 67, 196, 39, 81, 158, 1, 184, 27, 134, 79, 160, 3, 186, 29, 136, 77, 162, 5, 188, 31, 138, 75, 164, 7, 190, 33, 140, 73, 166, 9, 192, 35, 142, 71, 168, 11, 194, 37, 144, 69, 170, 13, 120, 0, 239, 106, 211, 54, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 197, 40, 225, 0, 0, 183, 26, 133, 80, 159, 2, 185, 28, 135, 78, 161, 4, 187, 30, 137, 76, 163, 6, 189, 32, 139, 74, 165, 8, 191, 34, 141, 72, 167, 10, 193, 36, 143, 70, 169, 12, 195, 38, 145, 68] : Array (Fin 240))[40*x.1.val+x.2.val]?.getD 0
def slot (j : Fin 30) : Fin 240 :=
  (#[181, 24, 131, 84, 155, 58, 179, 22, 129, 86, 153, 60, 177, 20, 127, 88, 151, 62, 175, 18, 125, 90, 149, 64, 173, 16, 123, 92, 147, 66] : Array (Fin 240))[j.val]?.getD 0

def chooseRow (s : Bool) (x : V) : V :=
  if 5 ≤ x.2.val ∧ x.2.val < 35 ∧ x.1=1 ∧ s=true then (5,x.2) else x
def recover (x : V) : Fin 240 :=
  pos (if 5 ≤ x.2.val ∧ x.2.val < 35 ∧ x.1=5 then (1,x.2) else x)

set_option maxRecDepth 14000
set_option maxHeartbeats 2500000

theorem decode : ∀ i : Fin 240, ∀ s : Bool, recover (chooseRow s (base i)) = i := by
  decide +kernel
theorem compatible : ∀ i : Fin 239, ∀ s t : Bool,
    Move (chooseRow s (base i.castSucc)) (chooseRow t (base i.succ)) := by
  decide +kernel
theorem locate : ∀ j : Fin 30, base (slot j) = (1,⟨j.val+5,by omega⟩) := by
  decide +kernel

def control (w : Bits) (x : V) : Bool :=
  if h : 5 ≤ x.2.val ∧ x.2.val < 35 then w ⟨x.2.val-5,by omega⟩ else false
def route (w : Bits) (i : Fin 240) : V := chooseRow (control w (base i)) (base i)

theorem legal (w : Bits) : Physical.valid (route w) := by
  apply (Physical.samePath _).mp
  constructor
  · intro i j e
    have h := congrArg recover e
    simpa only [route,decode] using h
  · rintro ⟨i,hi⟩ ⟨j,hj⟩ e
    change j=i+1 at e
    subst j
    exact compatible ⟨i,by omega⟩ _ _

theorem read (w : Bits) (j : Fin 30) : (route w (slot j)).1 = if w j then 5 else 1 := by
  unfold route
  rw [locate]
  have h : j.val+5 < 35 := by omega
  simp [chooseRow,control,h]
  cases w j <;> rfl

theorem distinguish : Function.Injective (fun w => Set.range (route w)) := by
  intro x y e
  change Set.range (route x) = Set.range (route y) at e
  funext j
  have mem : route x (slot j) ∈ Set.range (route y) := by
    rw [← e]
    exact ⟨_,rfl⟩
  obtain ⟨i,hi⟩ := mem
  have ii : i = slot j := by simpa only [route,decode] using congrArg recover hi
  subst i
  have r := congrArg Prod.fst hi
  rw [read,read] at r
  cases a : x j <;> cases b : y j <;> simp_all

theorem ends (w : Bits) : route w 0 = (1,0) ∧ route w 239 = (5,1) := by
  have a : base 0 = (1,0) := by decide +kernel
  have b : base 239 = (5,1) := by decide +kernel
  simp only [route,a,b]
  exact ⟨rfl,rfl⟩

theorem billion :
    ∃ family : Fin 1073741824 → Fin 240 → Fin 7 × Fin 40,
      (∀ j, Physical.valid (family j) ∧ family j 0 = (1,0) ∧ family j 239 = (5,1)) ∧
      Function.Injective (fun j => Set.range (family j)) ∧ ¬ Reader.visits 7 40 241 := by
  have size : Fintype.card Bits=1073741824 := by
    rw [Fintype.card_fun,Fintype.card_bool,Fintype.card_fin]
    decide
  let f := (Fintype.equivFinOfCardEq size).symm
  exact ⟨fun j => route (f j),fun _ => ⟨legal _,ends _⟩,distinguish.comp f.injective,
    TwoWidths.endpoints.2.2.2.2⟩
#print axioms decode
#print axioms compatible
#print axioms billion
end Choices
