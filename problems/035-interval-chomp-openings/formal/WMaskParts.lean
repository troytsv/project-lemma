import WOccupy
namespace Current.Wide
def Piece (f : Nat → Bool) (l r : Nat) := ∀ i, l≤i → i<r → f i=true
theorem certifyPiece {f : Nat → Bool} {l r : Nat}
    (u : each (fun i=>f (l+i)) (r-l)=true) : Piece f l r := by
  intro i w e
  have t:=fromEach u (i:=i-l) (by omega)
  simpa only [show l+(i-l)=i by omega] using t
theorem joinPiece {f : Nat → Bool} {l m r : Nat}
    (u : Piece f l m) (v : Piece f m r) : Piece f l r := by
  intro i x y
  by_cases d:i<m
  · exact u i x d
  exact v i (by omega) y
theorem finishPiece {f : Nat → Bool} {n : Nat}
    (v : Piece f 0 n) : each f n=true := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [each,v n (Nat.zero_le _) (by omega),ih (fun i l r=>v i l (by omega))]
    rfl

def actionAt (t : Nat) (d : Role) (s l r : Rows) (j i : Nat) : Bool :=
  let v:=s.line i
  let w:=(j >>> (32*i)) &&& 4294967295
  maskStep t d l r v w false && maskStep t d l r v w true
theorem assembleParts {t j : Nat} {d : Role} {p l r : Page}
    (v : Piece (actionAt t d p.mask l.mask r.mask j) 0 p.mask.size) :
    masks t d p.mask l.mask r.mask j=true := finishPiece v
#print axioms assembleParts
end Current.Wide

