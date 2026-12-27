import ArchCapeDefs
namespace Current.Wide.Arch
open Interval Watch
noncomputable section
variable {a c k n i j r h g m u t x y b : Nat} {P Q : Pos}
namespace Relay
open Profile CapeRead
set_option maxHeartbeats 750000
theorem stick {v : Joint} {p : Tip} {f : Nat → Joint} {s : Nat}
    (h : stride pair pair s=s) (e : doneAt pair dropD v p s=1)
    (b : f 1=v) (u : f 2=dropD) (g : ∀ i, 3≤i → i≤3+2*m → f i=pair) :
    inside f p m s=1 := by
  induction m with
  | zero => rw [inside,b,u,g 3 (by omega) (by omega)];exact e
  | succ m ih =>
    rw [inside,g _ (by omega) (by omega),g _ (by omega) (by omega),h]
    exact ih fun i l r=>g _ l (by omega)

theorem twig {p : Tip} {f : Nat → Joint} {v t : Joint} {s : Nat}
    (h : stride pair pair s=s) (e : doneAt pair dropD v p s=1)
    (g : openAt t pair pair pair 3=s)
    (x : f (3+2*m+4)=t) (b : f 1=v) (u : f 2=dropD)
    (a : ∀ i, 3≤i → i<3+2*m+4 → f i=pair) :
    inside f p m (header m f 3)=1 := by
  rw [header,x,a (3+2*m+3) (by omega) (by omega),a (3+2*m+2) (by omega) (by omega),
      a (3+2*m+1) (by omega) (by omega),g]
  exact stick h e b u (fun i l r=>a _ l (by omega))

theorem twigD {f : Nat → Joint} (x : f (3+2*m+4)=pair) (b : f 1=cross) (u : f 2=dropD)
    (a : ∀ i, 3≤i → i<3+2*m+4 → f i=pair) :
    inside f noQ m (header m f 3)=1 :=
  twig (s:=342) (by decide +kernel) (by decide +kernel) (by decide +kernel) x b u a

theorem twigQ {f : Nat → Joint} (x : f (3+2*m+4)=lastN) (b : f 1=lastN) (u : f 2=dropD)
    (a : ∀ i, 3≤i → i<3+2*m+4 → f i=pair) :
    inside f right m (header m f 3)=1 :=
  twig (s:=258) (by decide +kernel) (by decide +kernel) (by decide +kernel) x b u a
#print axioms twigD
#print axioms twigQ
end Relay
end
end Current.Wide.Arch

