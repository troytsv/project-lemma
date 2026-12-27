import FullValue
namespace Layers.Ray
open Interval
noncomputable section
variable {a c r m i j k x y z l h p q u v d t b : Nat} {P Q W : Board}
set_option maxHeartbeats 1900000
set_option maxRecDepth 6000

/- r consecutive generator differences, m missing differences, a=m+r. -/
structure Size (a c r m : Nat) : Prop where
  am : r+m=a
  mc : m+1=c
  m3 : 3≤m
  rm : m+3≤r
  ev : r%2=0
  od : m%2=1

theorem Size.range (s : Size a c r m) : Range a c r := by
  rcases s with ⟨_,_,_,_,_,_⟩; exact ⟨by omega,by omega,by omega,by omega⟩

def Twin (a c : Nat) (P : Board) (x y : Nat) :=
  P x ∧ P y ∧ ¬D a c x y ∧ ¬D a c y x ∧ Loss a c off (duo a c P x y)
def covered (a c : Nat) (P : Board) (x : Nat) := ∃ y, Twin a c P x y

theorem Twin.left (g : Twin a c P x y) : covered a c P x := ⟨_,g⟩
theorem Twin.right (g : Twin a c P x y) : covered a c P y := by
  refine ⟨x,g.2.1,g.1,g.2.2.2.1,g.2.2.1,?_⟩
  have e : duo a c P y x=duo a c P x y := by
    funext z; apply propext; unfold duo cut; exact and_right_comm
  rw [e]; exact g.2.2.2.2

theorem covered.block (g : covered a c P x) : ¬goodAt a c off P x := by
  obtain ⟨y,_,p,h,_,w⟩ := g
  exact fun v => (recursion.mp v.2).2 ⟨y,⟨p,h⟩,w⟩

theorem add (P : Board) (u : l≤j) (v : j≤r) :
    pop P l r = pop P l j + pop P j r := by
  induction v with
  | refl => rw [pop0 (l:=j) (r:=j) (by intro z h d; omega),Nat.add_zero]
  | @step k h ih =>
    rw [pop,pop,ite_eq_left (show j≤k from h),ite_eq_left (show l≤k from Nat.le_trans u h),ih,Nat.add_assoc]

theorem band (l₁ : l≤p) (u₁ : q≤u)
    (g : ∀ z, l≤z → z<u → (P z ↔ p≤z ∧ z<q)) :
    pop P l u=q-p := by
  by_cases e : p≤q
  · rw [add P l₁ (by omega : p≤u),add P e u₁,
      pop0 (l:=l) (r:=p) (by intro z b t; rw [g _ b (by omega)]; omega),
      pop0 (l:=q) (r:=u) (by intro z b t; rw [g _ (by omega) t]; omega),
      popfull (l:=p) (r:=q) (by intro z b t; rw [g _ (by omega) (by omega)]; omega)]
    omega
  rw [pop0 (by intro z b t; rw [g _ b t]; omega)]
  omega

theorem notch (l₁ : l≤p) (u₁ : q≤u) (lz : p≤x) (uz : x<q)
    (g : ∀ z, l≤z → z<u → (P z ↔ (p≤z ∧ z<q) ∧ z≠x)) :
    pop P l u+1=q-p :=
  (popDrop (P:=fun z => p≤z ∧ z<q) (by omega) (by omega) ⟨lz,uz⟩ g).trans
    (band l₁ u₁ (by intros; rfl))

theorem two (B : Board) (lx : l≤x) (ux : x<u) (ly : l≤y) (uy : y<u) (ne : x≠y)
    (g : ∀ z, l≤z → z<u → (B z ↔ z≠x ∧ z≠y)) :
    pop B l u+2=u-l := by
  have e := popDrop (P:=fun z => z≠x) ly uy (Ne.symm ne) g
  have v := notch (P:=fun z => z≠x) (Nat.le_refl l) (Nat.le_refl u) lx ux
    (by intro z l' u'; exact (and_iff_right ⟨l',u'⟩).symm)
  omega

theorem botOne (k : i<a) (g : ∀ z, z<a → (P z ↔ z≠i)) :
    bot a P+1=a := by
  unfold bot
  have := notch (P:=P) (Nat.le_refl 0) (Nat.le_refl a) (Nat.zero_le _) k
    (by intro z l' u'; rw [g _ u']; exact (and_iff_right ⟨l',u'⟩).symm)
  omega

theorem field (s : Size a c r m) (bound : ∀ x, P x → x<2*a)
    (down : ∀ j, j<a → T a P j → ∀ x, x≤j → j<x+r → P x) :
    Field a c r P := ⟨s.range,bound,down⟩

theorem evenRows (s : Size a c r m) (bound : ∀ z, P z → z<2*a)
    (bots : bot a P%2=0) (tops : pop (T a P) 0 a%2=0)
    (lo : ∀ j, j<a → T a P j → j<r)
    (down : ∀ j, j<a → T a P j → ∀ x, x≤j → j<x+r → P x) :
    Loss a c off P := by
  have g := s.range.wide
  have v : high a r P=0 := pop0 (fun _ l u h => Nat.not_lt_of_ge l (lo _ u h))
  have e := add (T a P) (Nat.zero_le _) g
  refine (loss (r:=r) ⟨field s bound down,?_⟩).mpr (.inl ⟨bots,?_,by rw [v]⟩)
  · exact fun _ _ _ _ l u h => False.elim (Nat.not_lt_of_ge l (lo _ u h))
  · unfold high at v; unfold low; omega

end
end Layers.Ray
