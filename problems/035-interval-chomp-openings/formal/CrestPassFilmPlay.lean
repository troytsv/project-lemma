import CrestPassFilmH
import DuoPassFilmHop
import CrestPassFilmTop
import CrestPassFilmRest
namespace Screen.DuoPass.Middle
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast Layers
open FifthHigh Narrow.Shore Film
variable {a c k m i j t x y z : Nat} {P : Board}
set_option maxHeartbeats 1900000
set_option maxRecDepth 5000

theorem Deck.film (s:Bounds a c k m) (d:ForkLaw a c k m) (h:Deck a c k m P)
    (third:¬P (4*a+3)) (awake:¬goodAt a c off P (4*a-1))
    (free:little a m P+2≤spare a k m P)
    (ys:∀ j,3≤j → j≤5 → 4*a+k+j≠z → P (4*a+k+j)) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  have pair:P (4*a+k+3) ∨ P (4*a+k+4) := by
    by_cases e:4*a+k+3=z
    · exact .inr (ys _ (by omega) (by omega) (by omega))
    exact .inl (ys _ (by omega) (by omega) e)
  refine Interval.recursion.mpr ⟨id,?_⟩
  rintro ⟨x,p,r⟩
  by_cases b:x<4*a-m
  · exact h.small s d x b ⟨p,r⟩
  by_cases b:x<4*a-1
  · exact h.highAll s (by omega) b ⟨p,r⟩
  by_cases b:x=4*a-1
  · subst x;exact awake ⟨p,r⟩
  by_cases b:x=4*a
  · subst x;exact h.origin s ⟨p,r⟩
  by_cases b:x=4*a+1
  · subst x;exact (h.oneBase s).oddOut s (h.oneParity s) r
  by_cases b:x=5*a+1
  · subst x;exact h.tip4 s d third pair ⟨p,r⟩
  have cap:=h.cap _ p
  have g:x≠4*a+2:=by intro b;subst x;exact h.miss p
  have j:x≠5*a:=by intro b;subst x;exact h.no p
  have l:4*a+3≤x:=by omega
  have u:x<5*a:=by omega
  by_cases b:Flag a k (cut a c P x)
  · exact (h.root s l u p b).reject ⟨p,r⟩

  by_cases hd:Head a m (cut a c P x)
  · exact (h.mirror s l u p hd).reject ⟨p,r⟩
  have ny : ¬cut a c P x (4*a+k+3):=fun p=>b (.inl p)
  by_cases tip:cut a c P x (5*a-1)
  case neg =>
    have miss : 4*a+k+3=x ∨ 4*a+k+3=z:=by
      by_cases y:4*a+k+3=z
      · exact .inr y
      left;exact Classical.byContradiction fun n=>ny ⟨ys _ (by omega) (by omega) y,by unfold D;omega⟩
    apply (h.rest s l u p b third hd tip ?_).reject ⟨p,r⟩
    by_cases c:4*a+k+4=x ∨ 4*a+k+4=z
    · exact .inr ⟨ys _ (by omega) (by omega) (by omega),by unfold D;omega⟩
    exact .inl ⟨ys _ (by omega) (by omega) (by omega),by unfold D;omega⟩
  have f : late a k (cut a c P x)%2=1:=by
    have d : pop (cut a c P x) (4*a+k+3) (5*a)%2≠0:=fun t=>b (.inr t)
    rw [Rim.popAdd _ (j:=4*a+k+4) (by omega) (by omega),
      pop0 (by intro z l u p;rw [show z=4*a+k+3 by omega] at p;exact ny p)] at d
    unfold late;omega
  have play(y) (l':4*a+3≤y) (u':y≤4*a+k+2) (q:cut a c P x y)
      (away:¬duo a c P x y (4*a+k+2))
      (t:(y=4*a+k+2 ∧ little a m P+2≤spare a k m P) ∨ (y≤4*a+m ∧ little a m P+1≤spare a k m P)) :
      False:=by

    have new:=turnTop s h l u p b tip f l' u' q away (slackTop s l u p l' q t)
    exact (Interval.recursion.mp r).2 ⟨_,q,new.loss s d⟩
  by_cases w:cut a c P x (4*a+k+2)
  · exact play _ (by omega) (by omega) w (fun t=>t.2 (.inl rfl)) (.inl ⟨rfl,free⟩)
  by_cases a₀:∃ y, 4*a+3≤y ∧ y≤4*a+m ∧ cut a c P x y
  · obtain ⟨y,b,u,q⟩:=a₀
    exact play _ b (by omega) q (fun t=>w t.1) (.inr ⟨u,h.free⟩)
  exact (h.idle s l u p (fun z g v q=>a₀ ⟨_,g,v,q⟩)).reject ⟨p,r⟩
#print axioms Deck.film

end Screen.DuoPass.Middle
