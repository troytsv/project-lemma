import NearLineMiddleFringeTallBase
namespace NearPass.Index
open Interval NearRim Hall Band Anchor Two
noncomputable section
variable {a c x y i j l r z p h b t w u v m e : Nat} {P Q R : Board}
set_option maxHeartbeats 1800000
set_option maxRecDepth 4500

open Fold Switch
theorem edgeFour (s : Size a c) (f : Deck a c (a-4) P) (e:pop P (3*a+1) (3*a+(c-2))%2=0) :
    Quiet a c P (3*a-1) := by
  have := s.width;have := s.offset;have := s.even;have g:=f.origin
  let Q := duo a c P (3*a-1) (a+(c-2))
  have bound : ∀ z, Q z → z<2*a+(c-2) ∨ 3*a+(c-2-(c-1))≤z ∧ z<3*a+(c-2) := by
    intro z h
    have := h.1.2;have := h.2;unfold D at *;omega
  have row : ∀ z, 2*a≤z → z<2*a+(c-2) → Q z := by
    intro z l h;exact ⟨⟨f.before s l (by omega),by unfold D;omega⟩,by unfold D;omega⟩
  apply refute (y:=a+(c-2))
  refine ⟨survives (f.fullB _ (by omega) (by omega)) (by omega) (by omega),?_⟩
  refine (common s).mid (P:=Q) (j:=c-2) (duoFrame f.toFrame (by omega) (by omega)) (by omega)
    (by unfold k;omega) ?_ (fun _ j=>row _ (by omega) (by omega)) bound ?_ ?_ ?_
  · intro z j;unfold Q;rw [duoBefore (by omega) (by omega),and_iff_right (f.fullB _ (by omega) (by omega))];omega
  · unfold T
    rw [Gap.add _ (j:=2*a+(c-2)) (by omega) (by omega),popfull row,
      pop0 (by intro z l h p;have := bound _ p;omega)]
    omega
  · have j:pop Q (3*a+1) (3*a+(c-2))=pop P (3*a+1) (3*a+(c-2)):=
      popEq (fun z l d=>by unfold Q;rw [duoEq];exact and_iff_left (by unfold D;omega))
    rw [Gap.add _ (j:=3*a+1) (by omega) (by omega),
      pop0 (l:=3*a) (by intro z l h p;exact g ((show z=3*a by omega) ▸ p.1.1))]
    omega
  rw [pop0 (by intros;omega)]

theorem fourD (s:Size a c) (dl:DryLaw a c) (f:Deck a c (a-4) P)
    (last:P (3*a-1)) (e:pop P (3*a+1) (3*a+(c-2))%2=0)
    (l:3*a<z) (d:z<3*a+(c-2)) : Quiet a c P z:=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  intro p
  have w: k a c+3≤a-4:=by omega
  have g:=f.collapse s (x:=z) (by omega) d
  have ns:¬Bad a c (cut a c P z):=fun b=>badWin s ⟨g.toCore,w,g.pin,g.roof⟩ b p.2
  have h:pop (cut a c P z) (3*a+1) (3*a+(c-2))+1=pop P (3*a+1) (3*a+(c-2)):=
    dPop (by omega) (by omega) d p.1
  have eq:∀ x,3*a<x → x<3*a+(c-2) → (duo a c P z (3*a-1) x ↔ cut a c P z x):=
    fun x l d=>⟨And.left,fun p=>survives p (by omega) (by omega)⟩
  apply refute (y:=3*a-1) ⟨survives last (by omega) (by omega),?_⟩ p
  apply dl (g.collapse s (by omega) (by omega)) w (fun p=>p.2 (.inl rfl)) _ (noBadAt s eq ns)
  change pop (duo a c P z (3*a-1)) _ _%2=1
  rw [popEq (Q:=cut a c P z) (fun x l d=>eq _ (by omega) d)]
  omega

theorem fourQuiet (s:Size a c) (cl:FlexCLaw a c) (f:Deck a c (a-4) P)
    (last:P (3*a-1)) (e:pop P (3*a+1) (3*a+(c-2))%2=0) (ns:¬Bad a c P)
    (low:∀ t,2≤t → t<c-2 → t%2=0 → Quiet a c P (a+t)) :
    Loss a c off P:=by
  have :=s.width;have :=s.offset;have :=s.even;have :=s.odd;have ke : k a c=a+1-c := rfl
  have wide: k a c+3≤a-4:=by omega
  apply recursion.mpr;refine ⟨id,?_⟩
  rintro ⟨z,w⟩
  by_cases j:z<2*a
  · exact f.noB s low (fun p=>False.elim (p last))
      (fun _ l h n=>flankLaw s ⟨f.toCore,wide,f.pin,f.roof⟩ ns (by omega) (by omega) n)
      (lastAny s f.toCore f.roof (fun p=>False.elim (f.blank p))) j w
  by_cases b:z<3*a
  · by_cases x:z=3*a-1
    · subst z;exact edgeFour s f e w
    have y:z<3*a-3:=by
      have : z≠3*a-3 := fun h=>f.blank (h ▸ w.1)
      have : z≠3*a-2 := fun h=>f.noneY (h ▸ w.1)
      omega
    obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt j)
    have := (f.fullC _ (by omega) y).mp w.1
    by_cases h : d<c-2
    · exact cl f wide ns (.inr ⟨last,e,rfl⟩) h w
    obtain ⟨_,g⟩:=f.cReply s (by omega : c-2≤d) (by omega) (by omega)
    exact refute g.2 w
  obtain ⟨d,rfl⟩:=Nat.exists_eq_add_of_le (Nat.le_of_not_gt b)
  have g:d≠0:=fun h=>f.origin (by simpa [h] using w.1)
  by_cases h : d<c-2
  · exact fourD s (dryLaw s cl) f last e (by omega) (by omega) w
  by_cases g : d=c-2
  · subst d;exact f.pin w.1
  have := f.noD s w.1 (by omega) (f.roof _ w.1)
  have : 3*a+d≠4*a-5 := fun e=>f.tip rfl (e ▸ w.1)
  obtain ⟨_,m⟩:=f.dReply s (by omega : c-1≤d) (by omega) (by omega)
  exact refute m.2 w

end
end NearPass.Index
