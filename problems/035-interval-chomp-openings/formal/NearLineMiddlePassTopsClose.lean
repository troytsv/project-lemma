import NearLineMiddlePassTopsDouble
namespace NearPass.Index
open Interval NearRim Band Fold
noncomputable section
variable {a c x y i j l r z b t h m n : Nat} {P Q : Board}
set_option maxHeartbeats 1800000

open Anchor.Reserve
variable {u v w q d : Nat}

open Tops Switch

theorem openSix (s : Size a c) (sl : IsleStepLaw a c) (four : IsleFull a c)
    (wl : WideLaw a c) (ox : OddExit a c) : OpenSix a c := by
  intro P i f k
  refine Anchor.solve (Tops.State a c i) ?_ ⟨f,k⟩
  rintro Q ⟨g,d⟩
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd
  have term:=d.term s
  obtain ⟨odd,bad⟩:=term.stats s
  have fresh:=term
  obtain ⟨u,b,h,p,tr,v⟩:=fresh
  have island : Island a c Q:=.inr ⟨u,h,p,⟨_,tr⟩,.inl ⟨b,v⟩⟩
  have first : Q (3*a) → Q (3*a+1) := Tall.head tr (by omega)
  refine ⟨g.roof,?_,?_⟩
  · exact fun z l=>sl g bad odd island first (fun _ j h e=>term.low s wl ox g.toCore j h e) (.inl (by omega))
  intro z j w
  by_cases a' : z<3*a ∨ 3*a+(c-2)≤z
  · exact .inl (fun m=>sl g bad odd island first (fun _ j h e=>term.low s wl ox g.toCore j h e) a' ⟨w,m⟩)
  obtain ⟨t,rfl⟩:=Nat.exists_eq_add_of_le (show 3*a≤z by omega)
  rcases d with y|y|y
  · exact triple s four g y (by omega) w
  · exact twin s four wl ox g y (by omega) w
  exact Tops.guard s four wl ox g y (by omega) w

#print axioms openSix


end
end NearPass.Index
