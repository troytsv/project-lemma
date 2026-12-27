module

public import Proof.Spine

@[expose] public section
namespace Thin.Cord
open Fold

def shaft (i l h : Int) (p : Dot) := p.2=i ∧ l≤p.1 ∧ p.1≤h
def railKnots (j l h : Int) (q : Dot) := q.2=j ∧ l≤q.1 ∧ q.1<h

variable {r a i j l h b c k : Int}

theorem shortLeg (g : b≤k) (t : k≤b+1) (w : i=j ∨ i+1=j) :
    Leg r a (k,i) (b,j) := by
  simp only [Leg,col]; split <;> omega

theorem rail (r a : Int) (i j l h : Int) (near : i=j ∨ i+1=j) (lo : l≤h) :
    Chain r a (shaft i l h) (railKnots j l h) (l,i) (h,i) := by
  by_cases eq : l=h
  · apply (Strand.mark (r:=r) (a:=a) (l,i)).change
    · rintro ⟨p,q⟩;simp only [spot,shaft,Prod.mk.injEq];omega
    · exact fun _ u => False.elim u
    · rfl
    subst h; rfl
  have D := rail r a i j l (h-1) near (by omega)
  have v := D.bridge (Strand.mark (h,i)) (h-1,j)
    (shortLeg (by omega) (by omega) near) (shortLeg (by omega) (by omega) near)
    (by rintro _ e f; obtain rfl := (show _ = (h,i) from f); simp only [shaft] at e; omega)
    (fun _ _ u => False.elim u) (by simp only [railKnots];omega) (fun u => u)
  refine v.change ?_ ?_ rfl rfl
  · rintro ⟨x,y⟩; simp only [cup,shaft,spot,Prod.mk.injEq];omega
  rintro ⟨x,y⟩;simp only [cup,railKnots,spot,Prod.mk.injEq,noneAt,or_false];omega
termination_by (h-l).toNat
decreasing_by omega

def jewels (i c l h : Int) (p : Dot) :=
  shaft i l h p ∨ (p.2=c ∧ l<p.1 ∧ p.1≤h ∧ p.1%2=0)
def hooks (j b l h : Int) (q : Dot) := (q.2=j ∨ q.2=b) ∧ l≤q.1 ∧ q.1<h

/-- Decorate each second rail link with the even-level mark beside it.
    All auxiliary claims stay in the layer of the replaced link. -/
theorem adorned (r i c j b l h : Int) (lo : l≤h) (near : i=j ∨ i+1=j)
    (ne : i≠c) (neq : j≠b)
    (attach : ∀ k, k%2=0 → Leg r 0 (k-1,i) (k-1,b) ∧ Leg r 0 (k,c) (k-1,b) ∧
      Leg r 0 (k,c) (k-1,j)) :
    Chain r 0 (jewels i c l h) (hooks j b l h) (l,i) (h,i) := by
  by_cases eq : l=h
  · refine (Strand.mark (r:=r) (a:=0) (l,i)).change ?_ (fun _ z => False.elim z) rfl ?_
    · rintro ⟨x,y⟩; simp only [spot,jewels,shaft,Prod.mk.injEq]; omega
    subst h; rfl
  have D := adorned r i c j b l (h-1) (by omega) near ne neq attach
  have nearH : Leg r 0 (h,i) (h-1,j) := shortLeg (by omega) (by omega) near
  by_cases even : h%2=0
  · obtain ⟨u,v,w⟩ := attach h even
    have plus := D.bridge (Strand.mark (h,c)) (h-1,b) u v
      (by rintro ⟨x,y⟩;simp only [jewels,shaft,spot,Prod.mk.injEq];omega)
      (fun _ _ o => False.elim o) (by simp only [hooks];omega) (fun o => o)
    have all' := plus.bridge (Strand.mark (h,i)) (h-1,j) w nearH
      (by rintro ⟨x,y⟩;simp only [cup,jewels,shaft,spot,Prod.mk.injEq];omega)
      (fun _ _ o => False.elim o) (by simp only [cup,spot,Prod.mk.injEq,noneAt,hooks,or_false];omega)
      (fun o => o)
    refine all'.change ?_ ?_ rfl rfl
    · rintro ⟨x,y⟩; simp only [cup,jewels,shaft,spot,Prod.mk.injEq];omega
    rintro ⟨x,y⟩;simp only [cup,hooks,spot,Prod.mk.injEq,noneAt,or_false];omega
  have plus := D.bridge (Strand.mark (h,i)) (h-1,j)
    (shortLeg (by omega) (by omega) near) nearH
    (by rintro ⟨x,y⟩;simp only [jewels,shaft,spot,Prod.mk.injEq];omega)
    (fun _ _ o => False.elim o) (by simp only [hooks];omega) (fun o => o)
  refine plus.change ?_ ?_ rfl rfl
  · rintro ⟨x,y⟩;simp only [cup,jewels,shaft,spot,Prod.mk.injEq];omega
  rintro ⟨x,y⟩;simp only [cup,hooks,spot,Prod.mk.injEq,noneAt,or_false];omega
termination_by (h-l).toNat
decreasing_by omega

end Thin.Cord
