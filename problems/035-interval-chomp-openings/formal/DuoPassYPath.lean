import DuoPassYCycle
namespace Screen.DuoPass.Y
open Interval Current.Wide.Arch Current.Wide.Arch.CrestPass
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
noncomputable section
variable {a c k m i j x y t s b : Nat} {P Q : Board}
set_option maxRecDepth 5000
set_option maxHeartbeats 1200000


namespace Cycle

def path (p q h j : Bool) (b d : Nat) :=
  (((p=true ∧ q=true) ∨ (h=true ∧ j=true)) ∧
    ((b≤1 ∧ b=d+cost p q+cost h j) ∨
     (b=3 ∧ d=3 ∧ p=q ∧ h=j))) ∨
  (b=3 ∧ d=2 ∧ p=true ∧ q=true ∧ h=false ∧ j=true) ∨
  (b=2 ∧ d=0 ∧ p=true ∧ q=false ∧ h=true ∧ j=true)

def head (z p q h j w : Bool) (b d : Nat) :=
  (((p=true ∧ q=true) ∨ (h=true ∧ j=true)) ∧
    ((b≤1 ∧ b=d+cost z w+cost p q+cost h j) ∨
      (b=0 ∧ d=3 ∧ p=q ∧ h=j ∧ z=w))) ∨
  (b=0 ∧ d=2 ∧ z=w ∧ p=true ∧ q=true ∧ h=false ∧ j=true) ∨
  (b=0 ∧ d=0 ∧ z=false ∧ w=true ∧ p=true ∧ q=false ∧ h=true ∧ j=true)

theorem go {z : Stamp} {u v : Joint} (d : Nat)
    (hz : z ∈ bank) (hu : u ∈ glyphs) (hv : v ∈ glyphs)
    (f : path z.prev u.q u.h v.h z.debt d) :
    (⟨stride u v z.active,z.tip,v.q,d⟩:Stamp) ∈ bank := by
  have g := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp pass _ hz) _ hu) _ hv
  rw [Bool.and_eq_true] at g
  rcases f with ⟨l,w⟩|⟨a,e,p,q,y,r⟩|⟨a,e,p,q,y,r⟩
  · have h : valid z u v = true := by simpa [valid] using l
    have h' : direct z u v = true ∧ z.debt-charge z u v=d := by
      rcases w with ⟨j,m⟩|⟨b,r,p,t⟩
      · have u' : z.debt<2 := by omega
        have a' : charge z u v≤z.debt := by unfold charge; omega
        constructor
        · simp [direct,u',allowedZ,h,a']
        unfold charge;omega
      simp [direct,h,charge,b,p,t,cost,r]
    have g' := g.1
    rw [h'.1] at g'
    simp only [↓reduceIte,decide_eq_true_eq,stepZ,h'.2] at g'
    exact g'
  · have y' : cross z u v = true := by simp [cross,a,p,q,y,r]
    have g' := g.2
    simp only [y',Bool.true_or,↓reduceIte,decide_eq_true_eq,crossing,stepZ] at g'
    rwa [e]
  have y' : cross z u v = false := by simp [cross,a]
  have g' := g.2
  have t : crossed z u v=true := by simp [crossed,a,p,q,y,r]
  simp only [y',t,Bool.false_or,↓reduceIte,decide_eq_true_eq,crossing,stepZ] at g'
  rwa [e]

theorem beginRun {s b : Nat} {t u v : Joint} {z : Bool} {d : Nat}
    (r : (s,b) ∈ starts) (ht : t ∈ glyphs) (hu : u ∈ glyphs) (hv : v ∈ glyphs)
    (f : head z t.q u.q u.h v.h t.h b d) :
    (⟨openAt t u v s,z,v.q,d⟩:Stamp) ∈ bank := by
  have hz : z ∈ bits := by cases z <;> decide
  have g := List.all_eq_true.mp (List.all_eq_true.mp (List.all_eq_true.mp
    (List.all_eq_true.mp (List.all_eq_true.mp enter _ r) _ hz) _ ht) _ hu) _ hv
  simp only [Bool.and_eq_true] at g
  rcases f with ⟨l,w⟩|⟨a,e,m,p,q,y,r⟩|⟨a,e,m,n,p,q,y,r⟩
  · have h : (t.q && u.q || u.h && v.h) = true := by simpa using l
    rcases w with ⟨_,m⟩|⟨b',r,p,t',w'⟩
    · have h' : okStart (s,b) z t u v = true := by simp [okStart,h]; omega
      have g' := g.1.1
      have q : b-(cost z t.h+cost t.q u.q+cost u.h v.h)=d := by omega
      simp only [h',↓reduceIte,decide_eq_true_eq,start,q] at g'
      exact g'
    have h' : okStart (s,b) z t u v=true := by unfold okStart;rw [h];simp [b',p,t',cost,w']
    have g' := g.1.2
    rw [ite_eq_left (And.intro h' (by simp [b']))] at g'
    rw [r]
    exact of_decide_eq_true g'
  · have y' : crossOut (s,b) z t u v = true := by simp [crossOut,a,m,p,q,y,r]
    have g' := g.2
    simp only [y',Bool.or_true,↓reduceIte,decide_eq_true_eq,beginZ,start] at g'
    rwa [e]
  have y' : crossOut (s,b) z t u v = false := by simp [crossOut,q]
  have t' : crossIn (s,b) z t u v = true := by simp [crossIn,a,m,n,p,q,y,r]
  have g' := g.2
  simp only [y',t',Bool.true_or,↓reduceIte,decide_eq_true_eq,beginZ,start] at g'
  rwa [e]

#print axioms go
#print axioms beginRun
end Cycle

end
end Screen.DuoPass.Y

