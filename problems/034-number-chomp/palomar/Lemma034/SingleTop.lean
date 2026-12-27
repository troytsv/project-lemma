module

public import Lemma034.MirrorRows

@[expose] public section

namespace Chomp.Fan
open Numbers Series Exchange Box

variable {S U V : Pool} {m b x y z a d j f n k N : Nat}

theorem exchange_moves (S U : Pool) (x y : Nat) :
    remove S (remove S U x) y = remove S (remove S U y) x := by
  funext i
  exact propext ⟨fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩,fun h => ⟨⟨h.1.1,h.2⟩,h.1.2⟩⟩

theorem nested (g : Numerical S m) (U : Pool) (p : above S x y) :
    remove S (remove S U y) x=remove S U x := by
  funext i
  apply propext
  exact ⟨fun h => ⟨h.1.1,h.2⟩,fun h =>
    ⟨⟨h.1,fun w => h.2 (chain g p w)⟩,h.2⟩⟩

end Chomp.Fan
