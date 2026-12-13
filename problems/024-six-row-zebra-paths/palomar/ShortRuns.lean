module

public import Tight

@[expose] public section

namespace ShortSix
open Zebra Finset
set_option maxHeartbeats 6000000
set_option maxRecDepth 40000
set_option synthInstance.maxSize 512
set_option synthInstance.maxHeartbeats 500000

def run1 (i : Fin 1) : Cell6 1 :=
  (#[(0,0)] : Array (Cell6 1))[i.val]?.getD (0,0)

theorem lower1 : HasZebraPath 6 1 1 := by
  refine ⟨run1,?_⟩
  unfold IsPath Function.Injective
  decide +kernel
#print axioms lower1

def run2 (i : Fin 1) : Cell6 2 :=
  (#[(0,0)] : Array (Cell6 2))[i.val]?.getD (0,0)

theorem lower2 : HasZebraPath 6 2 1 := by
  refine ⟨run2,?_⟩
  unfold IsPath Function.Injective
  decide +kernel
#print axioms lower2

def run3 (i : Fin 2) : Cell6 3 :=
  (#[(0,0),(3,2)] : Array (Cell6 3))[i.val]?.getD (0,0)

theorem lower3 : HasZebraPath 6 3 2 := by
  refine ⟨run3,?_⟩
  unfold IsPath Function.Injective
  decide +kernel
#print axioms lower3

def run4 (i : Fin 5) : Cell6 4 :=
  (#[(2,1),(5,3),(3,0),(1,3),(4,1)] : Array (Cell6 4))[i.val]?.getD (0,0)

theorem lower4 : HasZebraPath 6 4 5 := by
  refine ⟨run4,?_⟩
  unfold IsPath Function.Injective
  decide +kernel
#print axioms lower4

def run5 (i : Fin 26) : Cell6 5 :=
  (#[(0,4),(3,2),(0,0),(2,3),(4,0),(1,2),(4,4),(2,1),(5,3),(3,0),(0,2),(3,4),(1,1),(4,3),(2,0),(5,2),(2,4),(0,1),(3,3),(5,0),(2,2),(5,4),(3,1),(1,4),(4,2),(1,0)] : Array (Cell6 5))[i.val]?.getD (0,0)

theorem lower5 : HasZebraPath 6 5 26 := by
  refine ⟨run5,?_⟩
  unfold IsPath Function.Injective
  decide +kernel
#print axioms lower5

def run6 (i : Fin 31) : Cell6 6 :=
  (#[(4,0),(1,2),(4,4),(2,1),(0,4),(3,2),(1,5),(4,3),(2,0),(0,3),(3,5),(5,2),(2,4),(0,1),(3,3),(1,0),(4,2),(1,4),(3,1),(5,4),(2,2),(4,5),(1,3),(3,0),(5,3),(2,5),(0,2),(3,4),(5,1),(2,3),(5,5)] : Array (Cell6 6))[i.val]?.getD (0,0)

theorem lower6 : HasZebraPath 6 6 31 := by
  refine ⟨run6,?_⟩
  unfold IsPath Function.Injective
  decide +kernel
#print axioms lower6

def run7 (i : Fin 36) : Cell6 7 :=
  (#[(5,0),(2,2),(4,5),(1,3),(4,1),(2,4),(5,6),(3,3),(1,0),(4,2),(2,5),(0,2),(3,0),(5,3),(3,6),(0,4),(2,1),(4,4),(1,2),(3,5),(5,2),(2,0),(0,3),(2,6),(5,4),(3,1),(1,4),(4,6),(2,3),(5,5),(3,2),(1,5),(4,3),(1,1),(3,4),(5,1)] : Array (Cell6 7))[i.val]?.getD (0,0)

theorem lower7 : HasZebraPath 6 7 36 := by
  refine ⟨run7,?_⟩
  unfold IsPath Function.Injective
  decide +kernel
#print axioms lower7

def run8 (i : Fin 41) : Cell6 8 :=
  (#[(0,7),(3,5),(5,2),(2,0),(0,3),(2,6),(5,4),(3,1),(1,4),(3,7),(0,5),(2,2),(4,5),(1,7),(3,4),(1,1),(4,3),(1,5),(4,7),(2,4),(0,1),(3,3),(1,0),(4,2),(2,5),(0,2),(3,0),(1,3),(3,6),(5,3),(2,1),(0,4),(2,7),(5,5),(3,2),(0,0),(2,3),(4,0),(1,2),(4,4),(1,6)] : Array (Cell6 8))[i.val]?.getD (0,0)

theorem lower8 : HasZebraPath 6 8 41 := by
  refine ⟨run8,?_⟩
  unfold IsPath Function.Injective
  decide +kernel
#print axioms lower8

def run9 (i : Fin 48) : Cell6 9 :=
  (#[(0,8),(3,6),(1,3),(4,5),(2,2),(5,0),(3,3),(5,6),(2,8),(0,5),(3,7),(5,4),(3,1),(0,3),(2,0),(5,2),(2,4),(4,7),(1,5),(3,2),(0,0),(2,3),(4,0),(1,2),(4,4),(1,6),(4,8),(2,5),(0,2),(3,0),(5,3),(2,1),(0,4),(2,7),(5,5),(3,8),(0,6),(3,4),(1,1),(4,3),(2,6),(5,8),(3,5),(1,8),(4,6),(1,4),(4,2),(1,0)] : Array (Cell6 9))[i.val]?.getD (0,0)

theorem lower9 : HasZebraPath 6 9 48 := by
  refine ⟨run9,?_⟩
  unfold IsPath Function.Injective
  decide +kernel
#print axioms lower9

def run10 (i : Fin 56) : Cell6 10 :=
  (#[(0,9),(3,7),(5,4),(3,1),(0,3),(2,0),(5,2),(2,4),(4,1),(1,3),(4,5),(1,7),(4,9),(2,6),(5,8),(3,5),(1,8),(4,6),(1,4),(4,2),(1,0),(3,3),(5,0),(2,2),(0,5),(2,8),(5,6),(3,9),(1,6),(4,8),(2,5),(0,2),(3,0),(5,3),(2,1),(4,4),(1,2),(4,0),(2,3),(5,1),(3,4),(1,1),(4,3),(1,5),(4,7),(1,9),(3,6),(5,9),(2,7),(0,4),(3,2),(5,5),(3,8),(0,6),(2,9),(5,7)] : Array (Cell6 10))[i.val]?.getD (0,0)

theorem lower10 : HasZebraPath 6 10 56 := by
  refine ⟨run10,?_⟩
  unfold IsPath Function.Injective
  decide +kernel
#print axioms lower10

def run11 (i : Fin 62) : Cell6 11 :=
  (#[(0,9),(2,6),(4,9),(1,7),(4,5),(1,3),(4,1),(2,4),(5,2),(2,0),(0,3),(3,1),(5,4),(2,2),(5,0),(3,3),(1,0),(4,2),(1,4),(4,6),(2,9),(5,7),(3,10),(0,8),(2,5),(0,2),(3,0),(5,3),(2,1),(0,4),(3,2),(5,5),(3,8),(0,10),(2,7),(4,10),(1,8),(3,5),(5,8),(2,10),(0,7),(3,9),(5,6),(2,8),(5,10),(3,7),(1,10),(4,8),(1,6),(4,4),(1,2),(4,0),(2,3),(5,1),(3,4),(1,1),(4,3),(1,5),(4,7),(1,9),(3,6),(5,9)] : Array (Cell6 11))[i.val]?.getD (0,0)

theorem lower11 : HasZebraPath 6 11 62 := by
  refine ⟨run11,?_⟩
  unfold IsPath Function.Injective
  decide +kernel
#print axioms lower11

def run12 (i : Fin 68) : Cell6 12 :=
  (#[(0,0),(3,2),(5,5),(2,7),(4,10),(1,8),(4,6),(1,4),(3,1),(0,3),(2,0),(5,2),(3,5),(0,7),(2,10),(5,8),(3,11),(0,9),(2,6),(5,4),(2,2),(5,0),(3,3),(1,0),(4,2),(2,5),(0,2),(3,0),(5,3),(2,1),(0,4),(3,6),(5,9),(2,11),(0,8),(3,10),(5,7),(2,9),(5,11),(3,8),(1,11),(4,9),(1,7),(4,5),(1,3),(4,1),(2,4),(5,6),(3,9),(0,11),(2,8),(4,11),(1,9),(4,7),(1,5),(4,3),(1,1),(3,4),(5,1),(2,3),(4,0),(1,2),(4,4),(1,6),(4,8),(1,10),(3,7),(5,10)] : Array (Cell6 12))[i.val]?.getD (0,0)

theorem lower12 : HasZebraPath 6 12 68 := by
  refine ⟨run12,?_⟩
  unfold IsPath Function.Injective
  decide +kernel
#print axioms lower12
end ShortSix
