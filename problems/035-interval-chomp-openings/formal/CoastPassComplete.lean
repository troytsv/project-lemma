import CoastPassBowPlay
import CrossSimple
import GapPassComplete
import CrestPassNone
namespace Screen.Coast
open Interval Layers Current.Wide.Arch
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead Current.Wide.Arch.CrestPass
noncomputable section
variable {a c k n i j r x y z t b v : Nat} {P Q R : Board}
set_option maxHeartbeats 2400000
set_option maxRecDepth 5000

theorem returns (s:Bounds a c k n) : Returns a c k n :=
  ⟨GapPass.gaps s, Cross.simple s, Bay.firstLong s, crestNone s, wings s⟩

theorem exposed (s:Bounds a c k n) (t:DuoPass.Two a c n)
    (h:earlier a c n P) (b:x<base a n) (p:goodAt a c off P x) :
    ∃ i, slot n i ∧ x=4*a+i :=
  locked s h (returns s) t (fun f=>CrestPass.shortA s.toSize s.e s.l s.w f) b p

theorem complete (s:Params a c r n) (l:10≤n) (w:3*n≤r)
    (m:DuoPass.Rows a c n) : Tests a c r n :=
  let b:=bounds s l w
  link s l w (returns b) m (fun f=>CrestPass.shortA b.toSize b.e l b.w f)

theorem byCases (s:Params a c r n) (l:10≤n) (w:3*n≤r)
    (t:DuoPass.Two a c n) (d:DuoPass.Next a c n) : Tests a c r n :=
  ⟨fun _ h _ b _ p=>exposed (bounds s l w) t h b p,
   DuoPass.two s (by omega) t,DuoPass.next s d⟩

#print axioms returns
#print axioms exposed
#print axioms complete
#print axioms byCases
end
end Screen.Coast
