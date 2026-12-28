import LatinRepairBoard

/-! Check the original board at a small working strip, separately from
the large sufficient width in the interval theorem. -/
open LatinGrid LatinRectangle Finset
namespace LatinRepair.Literal

def desk : Strip 9 2 := ⟨3,by decide,by decide,by decide,by decide⟩

def given : Fin 3 → Fin 9 → Fin 9 :=
  ![![1,0,2,3,4,5,6,7,8], ![2,0,3,4,5,6,7,8,1], ![3,4,0,5,6,7,8,1,2]]

def original : Fin 3 → Fin 9 → Fin 9 :=
  ![![1,0,2,3,4,5,6,7,8], ![1,8,0,2,3,4,5,6,7], ![2,7,8,0,1,3,4,5,6]]

def filled : Fin 3 → Fin 9 → Fin 9 :=
  ![![1,2,0,4,3,5,6,7,8], ![2,0,4,3,5,6,7,8,1], ![3,4,5,0,6,7,8,1,2]]

def whereAt : Fin 3 → Fin 9 → Fin 9 :=
  ![![2,0,1,4,3,5,6,7,8], ![1,8,0,3,2,4,5,6,7], ![3,7,8,0,1,2,4,5,6]]

theorem read :
    (∀ i x, given i (original i x) = x) ∧ (∀ i j, original i (given i j) = j) ∧
    (∀ i x, filled i (whereAt i x) = x) ∧ (∀ i j, whereAt i (filled i j) = j) ∧
    (∀ c i j, filled i c = filled j c → i = j) ∧
    (∀ x i j, whereAt i x = whereAt j x → i = j) ∧
    given 0 1 = 0 ∧ given 1 1 = 0 := by decide

def rows (i : Fin 3) : Equiv.Perm (Fin 9) := ⟨original i, given i,read.1 i,read.2.1 i⟩

def output : Rectangle 3 9 where
  pos := fun i => ⟨whereAt i,filled i,read.2.2.1 i,read.2.2.2.1 i⟩
  distinctColumns := fun x _ _ h => read.2.2.2.2.2.1 x _ _ h

def alt : Rectangle 3 9 where
  pos := fun i => (output.pos i).trans (Equiv.swap 0 1)
  distinctColumns := fun x => (Equiv.swap 0 1).injective.comp (output.distinctColumns x)

def coins : Fin 3 → Coin 2 := ![0,1,1]
def bad : Fin 3 → Coin 2 := ![0,1,0]

theorem realizes :
    (∀ i x, desk.base (output.pos i x) = desk.land (coins i) (rows i x)) ∧
    (∀ i x, desk.base (alt.pos i x) = desk.land (coins i) (rows i x)) ∧
    desk.len 3 = 3 := by decide

theorem adverse :
    ¬desk.overflow rows coins ∧ desk.overflow rows bad ∧
    (univ.filter (fun i => desk.land (bad i) (rows i 4) = 1)).card = 3 ∧ desk.len 1 = 2 ∧
    (univ.filter (fun i => desk.land (bad i) (rows i 5) = 2)).card = 3 ∧ desk.len 2 = 2 := by
  have good : ∀ x d,
      (univ.filter (fun i => desk.land (coins i) (rows i x) = d)).card ≤ desk.len d := by decide
  have h : (univ.filter (fun i => desk.land (bad i) (rows i 4) = 1)).card = 3 := by decide
  have h' : desk.len 1 = 2 := by decide
  exact ⟨fun ⟨x,d,hu⟩ => hu.not_ge (good x d), ⟨4,1,h'.trans_lt (h.symm ▸ by decide)⟩,
    h,h',by decide,by decide⟩

theorem scores :
    raw rows = 124 ∧ imbalance output = 128 ∧ imbalance alt = 122 := by
  have h : threeN rows = 372 ∧ threeN output.pos = 384 ∧ threeN alt.pos = 366 := by decide
  have h₁ := three_cast rows
  have h₂ := three_cast output.pos
  have h₃ := three_cast alt.pos
  rw [h.1] at h₁
  rw [h.2.1] at h₂
  rw [h.2.2] at h₃
  norm_num at h₁ h₂ h₃
  change raw rows = 124 ∧ raw output.pos = 128 ∧ raw alt.pos = 122
  exact ⟨by linarith,by linarith,by linarith⟩

/-- Scoring displayed rows as positions would hide the effect of the exchange. -/
theorem forward :
    raw (fun i => (rows i).symm) = 110 ∧
    raw (fun i => (output.pos i).symm) = 104 ∧
    raw (fun i => (alt.pos i).symm) = 104 ∧
    imbalance output ≠ imbalance alt := by
  have h : threeN (fun i => (rows i).symm) = 330 ∧
      threeN (fun i => (output.pos i).symm) = 312 ∧
      threeN (fun i => (alt.pos i).symm) = 312 := by decide
  have a := three_cast (fun i => (rows i).symm)
  have b := three_cast (fun i => (output.pos i).symm)
  have c := three_cast (fun i => (alt.pos i).symm)
  rw [h.1] at a
  rw [h.2.1] at b
  rw [h.2.2] at c
  norm_num at a b c
  exact ⟨by linarith,by linarith,by linarith,by rw [scores.2.1,scores.2.2]; norm_num⟩

end LatinRepair.Literal
