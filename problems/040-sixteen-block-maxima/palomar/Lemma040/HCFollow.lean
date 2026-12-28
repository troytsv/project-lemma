module

public import Lemma040.HCStep
public import Lemma040.HLTerminal

@[expose] public section

namespace Heavy16.Price
open Finset Prefix16 Cov.HighSuffix
set_option autoImplicit false
set_option maxHeartbeats 1200000

/-- A derivation extends the given head, using the given eleven throughout.
    The result remembers the literal price and the entire map from the original
    board to its price row. The weights need no sign, mass or capacity hypothesis. -/
theorem follow {J : Family} {v : Weight} {R : List Nat}
    (board : ∀ S ∈ J, S ⊆ range 16) (count : J.card = 11)
    (four : ∀ S ∈ J, S.card = 4) (meet : ∀ S ∈ J, ∀ T ∈ J, (S ∩ T).Nonempty)
    (tree : Derivation R) :
    ∀ (F : Family) (e : Equiv.Perm Nat), Head J F v → fixes e → send e F = fam R →
      ∃ G f B q b g, F ⊆ G ∧ Head J G v ∧ Question.legal B ∧ fixes f ∧
        send f G = fam B ∧ Literal B q b g := by
  induction tree with
  | price ok _ lit =>
    intro F e hd fx link
    exact ⟨F,e,_,_,_,_,Subset.rfl,hd,ok,fx,link,lit⟩
  | @branch R cuts goals ok room paid _ _ ih =>
    intro F e hd fx link
    obtain ⟨S,_,nextHead,a,good,full⟩ := extend_head board count four meet hd fx link ok room
    rcases paid.apply good with ⟨_,_,_,bill⟩ | ⟨B,hB,ren⟩
    · have valid := prepend_good ok good
      exact ⟨insert S F,e,a :: R,_,_,_,subset_insert S F,nextHead,valid,fx,full,
        asPrice valid bill⟩
    · obtain ⟨u,fu,moved⟩ := turn ren
      have step : send (e.trans u) (insert S F) = fam B := by
        rw [send_twice,full,moved]
      obtain ⟨G,f,C,q,b,g,sub,rest⟩ := ih B hB (insert S F) (e.trans u) nextHead (after fx fu) step
      exact ⟨G,f,C,q,b,g,(subset_insert S F).trans sub,rest⟩

/-- The prices obtained from a stored derivation pay the original family.
    In particular, the marked masks include the full starting head. -/
theorem pay_given {A J F : Family} {w v : Weight} {R : List Nat} {e : Equiv.Perm Nat}
    (h : Scaled A w v) (j : Eleven A J v) (hd : Head J F v)
    (fx : fixes e) (link : send e F = fam R) (tree : Derivation R) :
    ∃ G p b g, F ⊆ G ∧ Head J G v ∧ High A G v p b g := by
  obtain ⟨G,f,B,q,b,g,sub,k,ok,ff,eq,lit⟩ :=
    follow (fun S hs => h.sub S (j.sub hs)) j.count j.four
      (fun S hs T ht => h.meet S (j.sub hs) T (j.sub ht)) tree F e hd fx link
  obtain ⟨p,price⟩ := HighLiteral16.terminal h (k.sub.trans j.sub) ok ff eq lit
  exact ⟨G,p,b,g,sub,k,price⟩

end Heavy16.Price
