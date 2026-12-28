module

public import Lemma040.PJBook6LL
public import Lemma040.PJBook6LR
public import Lemma040.PJBook6RL
public import Lemma040.PJBook6RR

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 6000000

namespace Cov.PreJoin.Book

def t6L : Road.Tree := (.fork 306 t6LL t6LR)
def r6L : List (List Nat) := r6LL ++ r6LR
theorem b6L : Slice 6 0 612 t6L r6L :=
  fuse b6LL b6LR (by decide +kernel)

def t6R : Road.Tree := (.fork 918 t6RL t6RR)
def r6R : List (List Nat) := r6RL ++ r6RR
theorem b6R : Slice 6 612 1225 t6R r6R :=
  fuse b6RL b6RR (by decide +kernel)

def t6 : Road.Tree := (.fork 612 t6L t6R)
def r6 : List (List Nat) := r6L ++ r6R
theorem b6 : Slice 6 0 1225 t6 r6 :=
  fuse b6L b6R (by decide +kernel)

end Cov.PreJoin.Book
