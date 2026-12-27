import PairedGame
namespace Twins
open JournalSix Fixed Interval
noncomputable section
variable {a c i k h q d n u t j v w : Nat} {P : Board}


variable {x y : Node} {g : Fork} {W : Layout} {b : Nat}

theorem Copy.play (s : Shape a c i k h q d) (l : Loom i h q d b)
    (r : Ready i h q d b g W) (f : Copy a k i (game i h g W) P) (z : P 0) :
    Wins a c .B P := by
  let n := (2+q)*a+i
  have bound {x : Node} (u : Inside i h q d x) : num a k i x<n := by
    have b := s.bounds u
    have := Nat.mul_le_mul_right a (Nat.add_le_add_left u.1 1)
    have en : (2+q)*a=(1+q)*a+a := by rw [show 2+q=1+q+1 by omega,Nat.succ_mul]
    unfold num;unfold n;omega
  induction sz : count P n using Nat.strongRecOn generalizing P g W with
  | ind sz0 ih =>
    apply Wins.answer z
    intro t ht u
    obtain ⟨x,p,rfl⟩ := (f t).mp ⟨by omega,ht⟩
    obtain ⟨y,g',W',v,ny,k2,eq⟩ := Ready.response l r p
    have f1 : Copy a k i (fun u => game i h g W u ∧ ¬Below q d x u)
        (remaining a c P (num a k i x)) :=
      Copy.cut s f (fun _ => r.valid) p (fun _ => .rfl)
    obtain ⟨a1,a2⟩ := (f1 _).mpr ⟨y,⟨v,ny⟩,rfl⟩
    refine .choose _ a2 (by omega) ?_
    have f2 := Copy.cut s f1 (G:=game i h g' W') (fun _ a => r.valid a.1)
      (x:=y) ⟨v,ny⟩ (fun t => by rw [eq];unfold both;grind)
    have w : count (remaining a c (remaining a c P (num a k i x)) (num a k i y)) n < count P n :=
      size_down (fun _ e => e.1.1) ht (fun t => t.1.2 (Fixed.self ..)) n (bound (r.valid p))
    exact ih _ (by omega) k2 f2 ⟨⟨z,by rintro ⟨_,_,e⟩;omega⟩,by rintro ⟨_,_,e⟩;omega⟩ rfl

def Answer (a c x y : Nat) :=
  0<y ∧ remaining a c (S a c) x y ∧ Wins a c .B (remaining a c (remaining a c (S a c) x) y)

theorem Answer.reject {x y : Nat} (r : Answer a c x y) : ¬opening a c x :=
  fun w => exclusive (Wins.choose y r.2.1 (Nat.ne_of_gt r.1) r.2.2) w.2.2

theorem Shape.returns (s : Shape a c i k h q d) (l : Loom i h q d b)
    (v : Inside i h q d x) (r : Ready i h q d b g W)
    (id : ∀ z, game i h g W z ↔ Inside i h q d z ∧ ¬Below q d x z) :
    Answer a c (a+i) (num a k i x) := by
  obtain ⟨u,p⟩ := (s.copy _).mpr ⟨x,v,rfl⟩
  have f := Copy.cut s s.copy (fun _ y => y) v id
  have z : remaining a c (remaining a c (S a c) (a+i)) (num a k i x) 0 :=
    ⟨⟨S.empty,by have := s.left; rintro ⟨_,_,e⟩;omega⟩,by rintro ⟨_,_,e⟩;omega⟩
  exact ⟨u,p,Copy.play s l r f z⟩
#print axioms Shape.returns

end
end Twins
