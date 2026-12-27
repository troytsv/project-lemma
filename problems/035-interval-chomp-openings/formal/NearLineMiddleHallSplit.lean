import NearLineMiddleHallSingle
namespace NearPass.Hall
open Interval NearRim
noncomputable section
variable {a c x y z i j r m b : Nat} {P Q : Board}

set_option maxHeartbeats 1000000


theorem minNear (u : Rows a c P) (l : L a c P%2=1) :
    ∃ b, b<k a c ∧ 0<b ∧ P (2*a+b) ∧ ∀ i, i<b → ¬P (2*a+i) := by
  obtain ⟨z,v,w,p,m⟩ := popMin (show pop P (2*a) (2*a+k a c)≠0 by unfold L at l; omega)
  have ne : z≠2*a := fun h => u.gap (h ▸ p)
  exact ⟨z-2*a,by omega,by omega,by rwa [show 2*a+(z-2*a)=z by omega],
    fun i j => m _ (by omega) (by omega)⟩

theorem mateOdd (h : HallMate a m P) (l : 0<b) (r : b<m)
    (p : P (2*a+b)) (mn : ∀ i, i<b → ¬P (2*a+i)) : b%2=1 := by
  obtain ⟨f,h⟩ := h
  by_cases w : b%2=0
  · obtain ⟨k,_,v,_⟩ := h _ l r p w
    exact False.elim (mn _ k v)
  omega

theorem splitOdd (s : Size a c) (ll : LowLaw a c) (hl : HighLaw a c)
    (u : Rows a c P) (o : above a P%2=1) (h : m≤c-2) (mate : HallMate a m P)
    (split : ∀ i, P i → 2*a≤i → i<2*a+m ∨ 2*a+k a c+m≤i) : ¬Loss a c off P := by
  have := s.width; have := s.offset
  have mk : m<k a c := by unfold k; omega
  by_cases h0 : F a c P=0
  · apply nearOdd s ll hl u.toFrame o u.gap
    intro z p; exact Nat.lt_of_not_ge (fun v => popVoid h0 v (u.bound _ p) p)
  obtain ⟨z,l,r,q⟩ := popPoint h0
  have fp : P (a+k a c) := (farForced s u.toFrame q l r).2
  have kk : a+k a c<2*a := by unfold k; omega
  by_cases lo : L a c P%2=0
  · let Q := cut a c P (a+k a c)
    have rr : Rows a c Q := u.keep (by omega)
    have n : above a Q+1=above a P := dPop (by omega) (by omega) kk fp
    have v : ∀ z, Q z → z<2*a+k a c := by
      intro i pi
      have v := u.bound _ pi.1
      unfold Q cut D k at pi; unfold k; omega
    have m' : L a c Q=L a c P := cPop (by omega) (by omega)
    have f0 : F a c Q=0 := pop0 (fun i l' _ p => Nat.not_lt_of_ge l' (v i p))
    exact done fp (near (P:=Q) s ll hl rr.toFrame v rr.zero rr.gap (by omega)
      (by rw [counts s,m',f0]; omega))
  obtain ⟨b,w,pos,p,mn⟩ := minNear u (by omega)
  have bm : b<m := by have := split _ p (by omega); omega
  have od := mateOdd mate pos bm p mn
  have special : ∀ x, b≤x → x≤m → P (a+x) →
      Rows a c (cut a c P (a+x)) ∧ above a (cut a c P (a+x))%2=0 ∧
      F a c (cut a c P (a+x))=F a c P := by
    intro x v j px
    have n : above a (cut a c P (a+x))+1=above a P := dPop (by omega) (by omega) (by omega) px
    refine ⟨u.keep (by omega),by omega,?_⟩
    apply popEq; intro i v' w'
    rw [bMove s (by omega) (by omega) (by omega) w']
    apply and_iff_left_of_imp; intro pi
    have := split _ pi (by omega); omega
  by_cases fo : F a c P%2=0
  · have pb := forced (i:=b) s u.toFrame p (by omega) (u.bound _ p) (by omega) (by omega)
    obtain ⟨rr,n,ff⟩ := special b (by omega) (by omega) pb
    have g : Far a c (cut a c P (a+b)) := by
      intro i pi v
      have x := ((bMove s (by omega) (by omega) v (u.bound _ pi.1)).mp pi).2
      by_cases k' : i<2*a+k a c
      · exact False.elim (mn (i-2*a) (by omega) (by rw [show 2*a+(i-2*a)=i by omega]; exact pi.1))
      omega
    have zero : L a c (cut a c P (a+b))=0 :=
      pop0 (fun _ l' r' v => Nat.not_lt_of_ge (g _ v l') r')
    exact done pb (far s ll hl ⟨rr,n,by rw [counts s,zero,ff]; omega⟩ g)
  by_cases gap : P (a+(b+1))
  · obtain ⟨rr,n,ff⟩ := special (b+1) (by omega) (by omega) gap
    have pb : cut a c P (a+(b+1)) (2*a+b) :=
      (bMove s (by omega) (by omega) (by omega) (u.bound _ p)).mpr ⟨p,.inl (by omega)⟩
    have g : Split a c b (cut a c P (a+(b+1))) := by
      intro i pi v
      have x := ((bMove s (by omega) (by omega) v (u.bound _ pi.1)).mp pi).2
      by_cases k' : i<2*a+b
      · exact False.elim (mn (i-2*a) (by omega) (by rw [show 2*a+(i-2*a)=i by omega]; exact pi.1))
      omega
    have one : L a c (cut a c P (a+(b+1)))=1 :=
      popSingle (by omega) (by omega) pb (fun _ l' r' pi => (g _ pi l').resolve_right (by omega))
    exact done gap (singleton s ll hl w od ⟨⟨rr,n,by rw [counts s,one,ff]; omega⟩,pb,g⟩)
  apply viaSingle s ll hl u o w od p
  intro i pi v
  have x := split _ pi v
  by_cases k' : i<2*a+b
  · exact False.elim (mn (i-2*a) (by omega) (by rw [show 2*a+(i-2*a)=i by omega]; exact pi))
  by_cases j : 2*a+b<i ∧ i<2*a+m
  · exact False.elim (gap (forced s u.toFrame pi v (u.bound _ pi) (by omega) (by omega)))
  omega

#print axioms splitOdd

end
end NearPass.Hall
