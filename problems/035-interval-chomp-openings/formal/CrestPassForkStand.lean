import CrestPassForkAdjacent
namespace Screen.DuoPass.FifthHigh
open Interval Layers Current.Wide.Arch
noncomputable section
variable {a c r m i b j x y k u v : Nat} {P : Board}
set_option maxHeartbeats 1500000
open Current.Wide.Arch.CrestPass
open Screen.Coast
open Current.Wide.Arch.Profile Current.Wide.Arch.CrestRead
open Screen.Coast.Narrow
set_option maxRecDepth 5000
namespace Fork
open Dawn


theorem Safe.sum (s : Bounds a c k m) (h : Safe a c k m P) : pop P (4*a+1) (5*a)%2=0 := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  have v:=h.evenX;unfold xs at v
  have w:=h.evenY;unfold tail at w
  rw [Rim.popAdd _ (j:=4*a+(k+2)) (by omega) (by omega),
    Rim.popAdd _ (l:=4*a+(k+2)) (j:=4*a+k+3+1) (by omega) (by omega),
    pop0 (l:=4*a+(k+2)) (by intro j l u p;have :=h.cap _ p (by omega);omega)]
  omega

theorem Safe.loss (s : Bounds a c k m) (h : Safe a c k m P) : Loss a c off P := by
  have :=s.sum;have :=s.offset;have :=s.w;have :=s.l
  induction t : count P (5*a) using Nat.strongRecOn generalizing P with
  | ind v ih =>
    refine Interval.recursion.mpr ⟨id,?_⟩
    rintro ⟨x,p,z⟩
    by_cases l : x≤4*a
    · exact h.low s l ⟨p,z⟩
    have r:=h.cap _ p (by omega)
    have total:=h.sum s
    obtain ⟨y,l',u',p',j,g⟩:=neighbor p (by omega : 4*a+1≤x) (by omega : x<5*a) total
    have dec:=size_down (Q:=duo a c P x y) (fun _ p=>p.1.1) p
      (fun p=>p.1.2 (.inl rfl)) (5*a) (by omega)
    have a₀ (u) (l : 1≤u) (w : u≤k+2) (e : xs a u P%2=0) :
        xs a u (duo a c P x y)%2=0 :=
      keepLeft p p' j (by omega) l' (by omega) (by omega) (g _ (by omega) (by omega) e) e
    have b₀ (u) (l : 1≤u) (w : u≤m) (e : tail a k u P%2=0) :
        tail a k u (duo a c P x y)%2=0 := by
      unfold tail at e ⊢
      apply keepRight p p' j (by omega) u' (by omega) (by omega) _ e
      rw [Rim.popAdd _ (j:=4*a+k+u+1) (by omega) (by omega)] at total
      exact g _ (by omega) (by omega) (by omega)
    refine (Interval.recursion.mp z).2 ⟨_,⟨p',by unfold D;omega⟩,ih _ (t ▸ dec)
      ⟨kept s.toSize h.f (by omega) (by omega),?_,fun x p=>h.cap _ p.1.1,
       a₀ _ (by omega) (by omega) h.evenX,b₀ _ (by omega) (by omega) h.evenY,
       fun i l u=>(h.sep _ l u).imp (a₀ _ l (by omega)) (b₀ _ l u)⟩ rfl⟩
    intro i u
    change duo a c P x y _ ↔ _
    rw [duo_eq,h.q _ u];apply and_iff_left;unfold Gone D;omega

#print axioms Safe.loss
end Fork

end
end Screen.DuoPass.FifthHigh
