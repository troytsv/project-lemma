import CrestPassMidSolid
import DuoPassFinal
namespace Screen.DuoPass.Middle
open Interval Layers Current.Wide.Arch Current.Wide.Arch.CrestPass Screen.Coast
noncomputable section
variable {a c k m i j x y z u v : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1900000
open FifthHigh Narrow.Shore
theorem Solid.loss (s:Bounds a c k m) (d:ForkLaw a c k m) (h:Solid a c k m P) :
    Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  induction n : count P (6*a) using Nat.strongRecOn generalizing P with
  | ind n ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,r⟩
    by_cases b:x<4*a-m
    · exact h.small s d x b ⟨p,r⟩
    by_cases b:x<4*a-1
    · exact h.highAll s (by omega) b ⟨p,r⟩
    by_cases b:x=4*a-1
    · subst x;exact h.awake ⟨p,r⟩
    by_cases b:x=4*a
    · subst x;exact h.origin s ⟨p,r⟩
    by_cases b:x=4*a+1
    · subst x;exact (h.oneBase s).oddOut s (h.oneParity s) r
    by_cases b:x=5*a+1
    · subst x;exact h.tip s d h.openY ⟨p,r⟩
    have cap:=h.cap _ p
    have g:x≠4*a+2:=by intro b;subst x;exact h.miss p
    have j:x≠5*a:=by intro b;subst x;exact h.no p
    have l:4*a+3≤x:=by omega
    have u:x<5*a:=by omega
    by_cases b:Flag a k (cut a c P x)
    · exact (h.root s l u p b).reject ⟨p,r⟩
    obtain ⟨v,f,_⟩:=Deck.flagOff s l u p h.openY b
    rcases h.balance x l v p b with e|⟨tip,free⟩
    · exact (h.mirror s l u p e).reject ⟨p,r⟩
    have play(y) (l':4*a+3≤y) (u':y≤4*a+k+2) (q:cut a c P x y)
        (away:¬duo a c P x y (4*a+k+2))
        (t:(y=4*a+k+2 ∧ little a m P+2≤spare a k m P) ∨ (y≤4*a+m ∧ little a m P+1≤spare a k m P)) :
        False:=by
      have new:=h.turn s l v p b tip f l' u' q away (slack s l v p l' q t)
      have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
        (fun p=>p.1.2 (.inl rfl)) (6*a) (by omega)
      exact (Interval.recursion.mp r).2 ⟨_,q,ih _ (n ▸ dec) new rfl⟩
    by_cases w:cut a c P x (4*a+k+2)
    · exact play _ (by omega) (by omega) w (fun t=>t.2 (.inl rfl)) (.inl ⟨rfl,free w.1⟩)
    by_cases a₀:∃ y, 4*a+3≤y ∧ y≤4*a+m ∧ cut a c P x y
    · obtain ⟨y,b,u,q⟩:=a₀
      exact play _ b (by omega) q (fun t=>w t.1) (.inr ⟨u,h.free⟩)
    exact (h.idle s l u p (fun z g v q=>a₀ ⟨_,g,v,q⟩)).reject ⟨p,r⟩

theorem early (s:Bounds a c k m) (d:ForkLaw a c k m) : Final.Early a c m := by
  have :=s.sum;have :=s.offset;have :=s.l;have :=s.w;have :=s.e
  intro P h x w
  apply Draw.front s _ d x (by omega)
  exact ⟨⟨⟨h.f,fun z p l=>by have :=h.top z p;omega⟩,h.x,h.two,
    h.full _ (by omega) (by omega)⟩,.inl (h.full _ (by omega) (by omega)),
    by rw [popfull (by intro z u v;exact h.full _ (by omega) (by omega))];omega⟩

#print axioms Solid.loss
#print axioms early

end
end Screen.DuoPass.Middle
