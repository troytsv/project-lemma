module

public import Lemma030.Lines

@[expose] public section

namespace Reflection

def a6 : Finset Line := {(0,0),(1,0),(3,0),(4,0),(0,1),(2,1)}
def va6 : Finset Line := {(-2,-1),(0,-1),(2,-1),(4,-1),(6,-1),(8,-1),(-3,0),(-1,0),(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(7,0),(-2,1),(0,1),(2,1),(4,1)}

theorem check_a6 : windows a6 va6 6 19 := by decide +kernel


def b6 : Finset Line := {(0,0),(1,0),(3,0),(-2,0),(0,1),(1,1)}
def vb6 : Finset Line := {(-5,-1),(-4,-1),(-1,-1),(0,-1),(1,-1),(2,-1),(5,-1),(6,-1),(-7,0),(-5,0),(-4,0),(-3,0),(-2,0),(-1,0),(0,0),(1,0),(2,0),(3,0),(4,0)}

theorem check_b6 : windows b6 vb6 6 19 := by decide +kernel


def c6 : Finset Line := {(0,0),(1,0),(3,0),(0,1),(1,1),(3,1)}
def vc6 : Finset Line := {(-3,-1),(-1,-1),(0,-1),(1,-1),(2,-1),(3,-1),(5,-1),(6,-1),(-3,0),(-1,0),(0,0),(1,0),(2,0),(3,0),(5,0),(6,0),(-3,1),(-1,1),(0,1)}

theorem check_c6 : windows c6 vc6 6 19 := by decide +kernel


def d6 : Finset Line := {(0,0),(1,0),(3,0),(0,1),(2,1),(3,1)}
def vd6 : Finset Line := {(-3,-1),(-2,-1),(-1,-1),(0,-1),(2,-1),(3,-1),(4,-1),(6,-1),(-1,0),(0,0),(1,0),(2,0),(3,0),(5,0),(6,0),(-2,1),(0,1),(1,1),(2,1)}

theorem check_d6 : windows d6 vd6 6 19 := by decide +kernel


end Reflection
