module

public import Separator

@[expose] public section


namespace Zebra.Kumar6
open Finset
set_option maxRecDepth 60000

abbrev Square := Cell 6 20

def label (v : Square) : ℕ :=
  (#[1, 2, 3, 4, 5, 6, 7, 8, 9, 10, 11, 12, 13, 14, 15, 16, 17, 18, 19, 20, 41, 42, 43, 44, 41, 42, 43, 44, 41, 42, 43, 44, 41, 42, 43, 44, 41, 42, 43, 44, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 0, 43, 44, 41, 42, 43, 44, 41, 42, 43, 44, 41, 42, 43, 44, 41, 42, 43, 44, 41, 42, 21, 22, 23, 24, 25, 26, 27, 28, 29, 30, 31, 32, 33, 34, 35, 36, 37, 38, 39, 40] : Array ℕ)[v.1.val*20+v.2.val]?.getD 0

def route (i : Fin 117) : Square :=
  (#[(1,0), (4,2), (1,4), (4,6), (1,8), (4,10), (1,12), (4,14), (1,16), (4,18), (2,15), (0,18), (3,16), (1,19), (4,17), (1,15), (4,13), (1,11), (4,9), (1,7), (4,5), (1,3), (4,1), (2,4), (0,1), (3,3), (5,0), (2,2), (0,5), (3,7), (0,9), (2,12), (0,15), (2,18), (5,16), (3,19), (0,17), (2,14), (0,11), (3,13), (5,10), (2,8), (5,6), (3,9), (0,7), (3,5), (5,2), (2,0), (0,3), (3,1), (5,4), (2,6), (5,8), (3,11), (5,14), (3,17), (0,19), (2,16), (0,13), (2,10), (5,12), (3,15), (1,18), (4,16), (1,14), (4,12), (1,10), (4,8), (1,6), (4,4), (1,2), (4,0), (2,3), (0,0), (3,2), (5,5), (3,8), (0,6), (2,9), (5,11), (2,13), (0,10), (3,12), (0,14), (2,17), (5,15), (3,18), (0,16), (2,19), (5,17), (3,14), (0,12), (3,10), (5,13), (2,11), (0,8), (3,6), (5,9), (2,7), (0,4), (2,1), (5,3), (3,0), (0,2), (2,5), (5,7), (3,4), (1,1), (4,3), (1,5), (4,7), (1,9), (4,11), (1,13), (4,15), (1,17), (4,19)] : Array Square)[i.val]?.getD (0,0)

theorem separates : Separates Move label := by
  unfold Separates
  decide +kernel

theorem counts : ((univ.image label).erase 0).card = 44 ∧
    (univ.filter (fun x => label x = 0)).card = 40 := by
  decide +kernel

theorem visit : IsPath Move route := by
  unfold IsPath Function.Injective
  decide +kernel

theorem upper {m : ℕ} (p : HasZebraPath 6 20 m) : m ≤ 117 := by
  obtain ⟨f,hf⟩ := p
  have b := separator_bound hf label separates
  rw [counts.1,counts.2,show Fintype.card Square = 120 by decide +kernel] at b
  omega

theorem maximum : IsGreatest {t | HasZebraPath 6 20 t} 117 :=
  ⟨⟨route,visit⟩,fun _ h => upper h⟩

theorem possible (t : ℕ) : HasZebraPath 6 20 t ↔ t ≤ 117 :=
  ⟨upper,fun h => ⟨_,path_shorten h visit⟩⟩

#print axioms separates
#print axioms counts
#print axioms visit
#print axioms maximum
#print axioms possible
end Zebra.Kumar6
