module

public import Separator

@[expose] public section


namespace Zebra.Kumar8
open Finset
set_option maxRecDepth 60000

abbrev Square := Cell 8 15

def label (v : Square) : ℕ :=
  (#[7, 8, 9, 1, 3, 2, 10, 11, 12, 1, 4, 2, 13, 14, 15, 16, 17, 18, 19, 20, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 1, 3, 2, 0, 0, 0, 1, 0, 2, 0, 0, 0, 1, 4, 2, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 2, 5, 1, 0, 0, 0, 2, 0, 1, 0, 0, 0, 2, 6, 1, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40, 41, 42, 43, 44, 45, 46, 47, 48, 2, 5, 1, 49, 50, 51, 2, 6, 1, 52, 53, 54] : Array ℕ)[v.1.val*15+v.2.val]?.getD 0

def route (i : Fin 111) : Square :=
  (#[(0,0), (2,3), (0,6), (2,9), (0,12), (3,14), (1,11), (4,13), (6,10), (3,8), (1,5), (3,2), (6,4), (4,1), (1,3), (3,6), (0,8), (2,5), (0,2), (3,0), (6,2), (3,4), (5,1), (7,4), (5,7), (7,10), (5,13), (2,11), (0,14), (3,12), (1,9), (4,7), (7,9), (5,12), (2,14), (0,11), (2,8), (0,5), (2,2), (5,0), (7,3), (5,6), (2,4), (0,7), (2,10), (0,13), (3,11), (1,14), (4,12), (1,10), (3,13), (6,11), (4,14), (1,12), (3,9), (1,6), (4,8), (6,5), (3,7), (1,4), (4,2), (1,0), (3,3), (6,1), (4,4), (6,7), (4,10), (7,12), (5,9), (7,6), (5,3), (2,1), (0,4), (2,7), (0,10), (2,13), (5,11), (7,8), (5,5), (7,2), (4,0), (1,2), (3,5), (1,8), (4,6), (6,3), (3,1), (0,3), (2,0), (5,2), (7,5), (5,8), (7,11), (5,14), (2,12), (0,9), (2,6), (5,4), (7,1), (4,3), (6,6), (4,9), (1,7), (3,10), (1,13), (4,11), (7,13), (5,10), (7,7), (4,5), (6,8)] : Array Square)[i.val]?.getD (0,0)

theorem separates : Separates Move label := by
  unfold Separates
  decide +kernel

theorem counts : ((univ.image label).erase 0).card = 54 ∧
    (univ.filter (fun x => label x = 0)).card = 44 := by
  decide +kernel

theorem visit : IsPath Move route := by
  unfold IsPath Function.Injective
  decide +kernel

theorem upper {m : ℕ} (p : HasZebraPath 8 15 m) : m ≤ 111 := by
  obtain ⟨f,hf⟩ := p
  have b := separator_bound hf label separates
  rw [counts.1,counts.2,show Fintype.card Square = 120 by decide +kernel] at b
  omega

theorem maximum : IsGreatest {t | HasZebraPath 8 15 t} 111 :=
  ⟨⟨route,visit⟩,fun _ h => upper h⟩

theorem possible (t : ℕ) : HasZebraPath 8 15 t ↔ t ≤ 111 :=
  ⟨upper,fun h => ⟨_,path_shorten h visit⟩⟩

#print axioms separates
#print axioms counts
#print axioms visit
#print axioms maximum
#print axioms possible
end Zebra.Kumar8
