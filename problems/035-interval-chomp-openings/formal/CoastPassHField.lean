import CoastPassHPort
import CoastPassHReply
import DuoPassWet
namespace Screen.DuoPass.Film
open Interval Screen.Coast Current.Wide.Arch
variable {a c k m i t:Nat} {P:Board}

theorem wetBound (s:Bounds a c k m) : High.Early a c k m := by
  intro P i h t f l u w e o q cap head ev b d
  exact wetEarly s f l u w e o q cap head ev b d

theorem Field.highReply (s:Bounds a c k m) (h:Field a c k m i t P)
    (e:pop P (4*a+k+2) (5*a-1)%2=1) : ∃ y,Answer a c P (4*a-1) y :=
  High.reply s h (High.nested s) (wetBound s) e

theorem Field.lastH (s:Bounds a c k m) (h:Field a c k m i t P)
    (e:pop P (4*a+k+2) (5*a-1)%2=1) : ¬goodAt a c off P (4*a-1) := by
  obtain ⟨_,r⟩:=h.highReply s e
  exact r.reject

#print axioms Field.highReply
#print axioms Field.lastH
end Screen.DuoPass.Film
