module

public import Lemma031.Graph47
public import Lemma031.Arith0
public import Lemma031.Arith1
public import Lemma031.Arith2
public import Lemma031.Arith3
public import Lemma031.Arith4
public import Lemma031.Arith5
public import Lemma031.Arith6

@[expose] public section

open Finset
namespace Stars15.Frame78
variable (z : Frame78)

theorem estate (q : Edge) (hq : q ∈ z.G) :
    Quint z.delta (z.w q) (z.tipCost q) (z.tipCount q) := by
  obtain ⟨_,p,k⟩ := z.tip78 q hq
  exact ⟨z.minimum q hq,p,by linarith only [k]⟩

theorem lineup {a b c d e : Edge} (enum : z.G = {a,b,c,d,e}) (p : Edge) (hp : p ∈ z.G) :
    4*z.w p + ((extra p a:ℝ)*z.w a + (extra p b:ℝ)*z.w b + (extra p c:ℝ)*z.w c + (extra p d:ℝ)*z.w d + (extra p e:ℝ)*z.w e) +
      z.tipCost p = 129-z.delta := by
  have u := (z.tip78 p hp).1
  rw [five_sum78 _ z.full enum] at u
  simpa only [add_assoc] using u

set_option maxHeartbeats 970000 in
/-- Every admissible reduced family is impossible. -/
theorem contradiction (z : Frame78) : False := by
  have o : ordered z.G = 6 := by rw [z.quint_order,z.three]
  obtain ⟨a,b,c,d,e,enum,nd,graph⟩ := Wide.graph47 z.G z.full o
  have distinct : a ≠ e ∧ b ≠ e ∧ c ≠ e ∧ d ≠ e ∧ c ≠ d := by
    simp only [List.nodup_cons,List.mem_cons,List.not_mem_nil,or_false,not_or] at nd
    exact ⟨nd.1.2.2.2,nd.2.1.2.2,nd.2.2.1.2,nd.2.2.2.1,nd.2.2.1.1⟩
  obtain ⟨nae,nbe,nce,nde,ncd⟩ := distinct
  have money : z.payment = z.tipCost a+z.tipCost b+z.tipCost c+z.tipCost d+z.tipCost e := by
    simpa only [payment,add_assoc] using five_sum78 z.tipCost z.full enum
  have jobs : z.uses = z.tipCount a+z.tipCount b+z.tipCount c+z.tipCount d+z.tipCount e := by
    simpa only [uses,add_assoc] using five_sum78 z.tipCount z.full enum
  have count : z.tipCount a+z.tipCount b+z.tipCount c+z.tipCount d+z.tipCount e ≤ 2 := jobs.symm.trans_le z.tips
  have mass : z.w a+z.w b+z.w c+z.w d+z.w e = 126-4*z.delta := by
    simpa only [add_assoc] using (five_sum78 z.w z.full enum).symm.trans z.all_mass
  have price := z.price
  rw [five_sum78 _ z.full enum] at price
  simp only [← add_assoc] at price
  have iso (ae : extra a e = 0) (be : extra b e = 0) (ce : extra c e = 0) (de : extra d e = 0) :
      Isolated (z.w a) (z.w b) (z.w c) (z.w d) (z.w e)
        (z.tipCost a+z.tipCost b+z.tipCost c+z.tipCost d+z.tipCost e) (z.tipCount a+z.tipCount b+z.tipCount c+z.tipCount d+z.tipCount e) := by
    rw [← jobs,← money]
    exact ⟨z.getSkipCE enum nce ce,z.getSkipDE enum nde de,z.getOffTwo enum nae ae nbe be⟩
  have ends (ae : extra a e = 0) (be : extra b e = 0) (cd : extra c d = 0) :
      Ends (z.w a) (z.w b) (z.w c) (z.w d) (z.w e)
        (z.tipCost a+z.tipCost b+z.tipCost c+z.tipCost d+z.tipCost e) := by
    rw [← money]
    exact ⟨z.getLeftPath enum nae ae ncd cd,z.getRightPath enum nbe be ncd cd⟩
  have ha : a ∈ z.G := by rw [enum]; simp
  have A := z.estate a ha
  have ra := z.lineup enum a ha
  have hb : b ∈ z.G := by rw [enum]; simp
  have B := z.estate b hb
  have rb := z.lineup enum b hb
  have hc : c ∈ z.G := by rw [enum]; simp
  have C := z.estate c hc
  have rc := z.lineup enum c hc
  have hd : d ∈ z.G := by rw [enum]; simp
  have D := z.estate d hd
  have rd := z.lineup enum d hd
  have he : e ∈ z.G := by rw [enum]; simp
  have E := z.estate e he
  have re := z.lineup enum e he
  have hit := z.getFull enum
  have loop (v : Edge) : extra v v = 0 := by simp [extra]
  rcases graph with
    ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ |
    ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ |
    ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ |
    ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ |
    ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ |
    ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩ |
    ⟨ab,ac,ad,ae,bc,bd,be,cd,ce,de⟩
  all_goals norm_num [loop, ef b a, ef c a, ef d a, ef e a, ef c b, ef d b, ef e b, ef d c, ef e c, ef e d,
      ab, ac, ad, ae, bc, bd, be, cd, ce, de, ← add_assoc] at ra rb rc rd re
  · exact scalar0 z.dn z.du A B C D E mass count price ra rb rc rd re
  · exact scalar1 z.dn z.du A B C D E mass count price ra rb rc rd re
  · exact scalar2 z.dn z.du A B C D E mass count price ra rb rc rd re hit
      (iso ae be ce de)
  · exact scalar3 z.dn z.du A B C D E mass count price ra rb rc rd re
  · exact scalar4 z.dn z.du A B C D E mass count price ra rb rc rd re hit
  · exact scalar5 z.dn z.du A B C D E mass count price ra rb rc rd re hit
      (iso ae be ce de) (ends ae be cd)
  · exact scalar6 z.dn z.du A B C D E mass count price ra rb rc rd re hit

end Stars15.Frame78
