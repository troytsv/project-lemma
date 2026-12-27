module

public import Lemma038.StableEdge

@[expose] public section

/-! Local exclusions on a row which pays a fork. All the neighboring
rows are actual elements of S. In particular a repeated endpoint of a
progression is still a forbidden endpoint. -/
namespace AbelianFour.Stability
open AbelianTriple
variable {G : Type*} [AddCommGroup G] {S T : Finset G} {y s a b c p : G}

def TypeAt (S T : Finset G) (y s a b c : G) : Prop :=
  First S y (a-s) (b-s) (c-s) ∨ Edge S T y s a b c

def NoFirst (S T : Finset G) (y s : G) : Prop :=
  ∀ a b c, Four T s a b c → ¬ First S y (a-s) (b-s) (c-s)

lemma V.named (v : V S T y s a) : ∃ b c, Four T s a b c ∧ TypeAt S T y s a b c := by
  obtain ⟨x,_,_,fork,b,c,h,e⟩ := v
  refine ⟨b,c,h,?_⟩
  rcases e with ⟨_,A⟩|⟨e,B⟩
  · exact .inl A
  right
  refine ⟨e,?_⟩
  rcases B with ⟨r,B⟩|⟨_,D⟩
  · exact .inl ⟨B,by rwa [show y+(a-b) = x by rw [r]; abel]⟩
  · exact .inr D

lemma V.either (v : V S T y s a) (h : Four T s a b c) :
    TypeAt S T y s a b c ∨ TypeAt S T y s a c b := by
  obtain ⟨i,j,f,e⟩ := v.named
  rcases h.cases i f.hc with r|r|r|r
  · exact (f.ac r.symm).elim
  · exact (f.bc r.symm).elim
  · subst i
    rcases h.cases j f.hd with t|t|t|t
    · exact (f.ad t.symm).elim
    · exact (f.bd t.symm).elim
    · exact (f.cd t.symm).elim
    · subst j
      exact .inl e
  · subst i
    rcases h.cases j f.hd with t|t|t|t
    · exact (f.ad t.symm).elim
    · exact (f.bd t.symm).elim
    · subst j
      exact .inr e
    · exact (f.cd t.symm).elim

lemma V.arrows (v : V S T y s a) (h : Four T s a b c) (no : NoFirst S T y s) :
    Edge S T y s a b c ∨ Edge S T y s a c b :=
  (v.either h).imp (fun e => e.resolve_left (no _ _ _ h))
    (fun e => e.resolve_left (no _ _ _ (Fund.last h)))

lemma edge_second (h : Four T s a b c) (e : Edge S T y s a b c)
    (m : Second S y (a-s) (b-s) (c-s)) : ¬ C S T y a := by
  intro direct
  obtain ⟨x,_,u,_,_,d,eq,sole,_,_,_,_,_,_,nf⟩ := direct
  have be := sole.2.2 b h.hc h.bc e.sole.2.1
  subst u
  subst x
  rcases e.cases with ⟨_,f⟩|z
  · exact nf f
  · exact z.absent m.below

lemma far (ft : Free T) (h : Four T s a b c) (y : G) :
    y+(a-s)-(c-s)-(c-s) ≠ y := by
  intro eq
  have diag : a+s=c+c := by
    apply add_left_cancel (a := y)
    calc
      y+(a+s) = y+(a-s)-(c-s)-(c-s)+(c+c) := by abel
      _ = y+(c+c) := congrArg (· + (c+c)) eq
  exact h.bd (ft _ h.hb _ h.hd _ h.ha diag).1

lemma diag_off (sep : Separate T) (h : Four T s a b c) (y : G) :
    y+(a-s)-(b-s)-(c-s) ≠ y := by
  intro eq
  have diff : a-b = c-s := by
    apply add_left_cancel (a := y)
    calc
      y+(a-b) = y+(a-s)-(b-s)-(c-s)+(c-s) := by abel
      _ = y+(c-s) := congrArg (· + (c-s)) eq
  exact h.bd (sep _ h.hb _ h.hc _ h.hd _ h.ha h.bc diff).1

lemma edge_third (ap : Free S) (ft : Free T) (sep : Separate T) (hy : y ∈ S)
    (h : Four T s a b c) (e : Edge S T y s a b c)
    (m : Third S y (a-s) (b-s) (c-s)) : ¬ C S T y c := by
  intro pay
  obtain ⟨j,hj,ne,r,_⟩ := total_out pay
  rcases h.cases j hj with eq|eq|eq|eq <;> subst j
  · exact no_pair (Fund.last h).swap pay r e.sole.2.1
  · rcases turn (Fund.last h.rot.swap) pay r with v|v
    · exact Rows.forbidden ap m.right hy (far ft h y) v.one (by abel)
    · exact Rows.forbidden ap m.tail hy (diag_off sep h y) v.two (by abel)
  · exact shared (Fund.front h.rot.swap).swap pay r e.sole.2.1
  · exact ne rfl

end AbelianFour.Stability
