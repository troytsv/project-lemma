module

public import Lemma030.Lines

@[expose] public section

namespace Reflection

def a4 : Finset Line := {(0,0),(1,0),(3,0),(0,1)}
def va4 : Finset Line := {(0,-1),(2,-1),(6,-1),(-3,0),(-1,0),(0,0),(1,0),(2,0),(3,0),(5,0),(6,0),(0,1)}

theorem check_a4 : windows a4 va4 4 12 := by decide +kernel


def b4 : Finset Line := {(0,0),(1,0),(0,1),(2,1)}
def vb4 : Finset Line := {(-2,-1),(0,-1),(2,-1),(-1,0),(0,0),(1,0),(2,0),(-2,1),(0,1),(2,1),(4,1),(-1,2)}

theorem check_b4 : windows b4 vb4 4 12 := by decide +kernel


def a5 : Finset Line := {(0,0),(1,0),(3,0),(4,0),(0,1)}
def va5 : Finset Line := {(0,-1),(2,-1),(6,-1),(8,-1),(-4,0),(-3,0),(-2,0),(-1,0),(0,0),(1,0),(2,0),(3,0),(4,0),(5,0),(6,0),(7,0)}

theorem check_a5 : windows a5 va5 5 16 := by decide +kernel


def b5 : Finset Line := {(0,0),(1,0),(3,0),(-2,0),(0,1)}
def vb5 : Finset Line := {(-4,-1),(0,-1),(2,-1),(6,-1),(-7,0),(-5,0),(-4,0),(-3,0),(-2,0),(-1,0),(0,0),(1,0),(2,0),(3,0),(4,0),(5,0)}

theorem check_b5 : windows b5 vb5 5 16 := by decide +kernel


def c5 : Finset Line := {(0,0),(1,0),(3,0),(0,1),(1,1)}
def vc5 : Finset Line := {(-1,-1),(0,-1),(1,-1),(2,-1),(5,-1),(6,-1),(-3,0),(-1,0),(0,0),(1,0),(2,0),(3,0),(5,0),(6,0),(-1,1),(0,1)}

theorem check_c5 : windows c5 vc5 5 16 := by decide +kernel


def d5 : Finset Line := {(0,0),(1,0),(3,0),(0,1),(2,1)}
def vd5 : Finset Line := {(-2,-1),(0,-1),(2,-1),(4,-1),(6,-1),(-3,0),(-1,0),(0,0),(1,0),(2,0),(3,0),(5,0),(6,0),(-2,1),(0,1),(2,1)}

theorem check_d5 : windows d5 vd5 5 16 := by decide +kernel


end Reflection
