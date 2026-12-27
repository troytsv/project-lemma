module

public import Init

@[expose] public section

namespace Thin.Fold

private theorem nextBit (x p : Int) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ y : Int, x ≤ y ∧ y ≤ x + 1 ∧ y % 2 = p := by
  by_cases h : x % 2 = p
  · exact ⟨x, Int.le_refl _, by omega, h⟩
  · exact ⟨x+1, by omega, Int.le_refl _, by omega⟩

-- Two consecutive choices at either end fix the parity uniquely.
private theorem ends (r m p : Int) (hp : 0 ≤ p) (hp' : p ≤ 1) :
    ∃ a b k : Int, m-r-2 ≤ a ∧ a < m-r ∧ r ≤ b ∧ b ≤ r+1 ∧
      a % 2 = p ∧ b % 2 = 1-p ∧ a+b = 2*k+1 := by
  obtain ⟨a, al, ah, ap⟩ := nextBit (m-r-2) p hp hp'
  obtain ⟨b, bl, bh, bp⟩ := nextBit r (1-p) (by omega) (by omega)
  exact ⟨a, b, a/2+b/2, al, by omega, bl, bh, ap, bp, by omega⟩

-- Even when the width excess is four, there is room to add two.
private theorem room (r m a b c d k l u : Int) (hm : r+4 ≤ m)
    (al : m-r-2 ≤ a) (bh : b ≤ r+1) (cl : m-r-2 ≤ c) (dh : d ≤ r+1)
    (ak : a+b = 2*k+1) (ck : c+d = 2*l+1) (ap : a % 2 = u)
    (four : m=r+4 → r%2=0 → u=1) :
    b-a+1+(d-c+1)+2 ≤ 2*r := by
  by_cases h : m = r+4
  · by_cases e : r%2 = 0
    · have p := four h e
      have ha : 3 ≤ a := by omega
      have hab : b-a+1 ≤ r-2 := by omega
      omega
    · have hab : b-a+1 ≤ r-1 := by omega
      have hcd : d-c+1 ≤ r-1 := by omega
      omega
  · omega

private theorem offset (a b c d k l m r : Int)
    (al : m-r-2 ≤ a) (ah : a < m-r) (bl : r ≤ b) (bh : b ≤ r+1)
    (cl : m-r-2 ≤ c) (ch : c < m-r) (dl : r ≤ d) (dh : d ≤ r+1)
    (ak : a+b = 2*k+1) (ck : c+d = 2*l+1) :
    ∃ z : Int, c-2 ≤ z ∧ z ≤ c ∧ z%2 = c%2 ∧
      (a+b+2 = z+d ∨ z+d+2 = a+b) := by
  by_cases same : a+b = c+d
  · exact ⟨c-2, Int.le_refl _, by omega, by omega, Or.inr (by omega)⟩
  · have l₁ : m-2 ≤ a+b := by omega
    have h₁ : a+b ≤ m := by omega
    have l₂ : m-2 ≤ c+d := by omega
    have h₂ : c+d ≤ m := by omega
    exact ⟨c, by omega, Int.le_refl _, rfl, by omega⟩

theorem choose (r m u v : Int) (_hr : 6 ≤ r) (lo : r+3 ≤ m) (_hi : m ≤ 2*r)
    (ub : 0≤u) (ut : u≤1) (vb : 0≤v) (vt : v≤1)
    (three : m=r+3 → u=0 ∧ v=(r+1)%2) (four : m=r+4 → r%2=0 → u=1) :
    ∃ A B C D : Int, 2≤A ∧ m-r-2≤A ∧ A<m-r ∧ r≤B ∧ B≤r+1 ∧ B≤m-2 ∧
      (B=m-2 → m=r+3 ∧ r%2=0) ∧ 0≤C ∧ m-r-4≤C ∧ C<m-r ∧
      r≤D ∧ D≤r+1 ∧ D≤m-3 ∧ A%2=u ∧ B%2=1-u ∧ C%2=v ∧ D%2=1-v ∧
      B-A+1+(D-C+1)≤2*r ∧ (A+B+2=C+D ∨ C+D+2=A+B) := by
  by_cases h : m = r+3
  · obtain ⟨hu, hv⟩ := three h
    by_cases e : r%2 = 0
    · refine ⟨2, r+1, 1, r, ?_, ?_, ?_, ?_, ?_, ?_, fun _ => ⟨h,e⟩,
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inr ?_⟩
      all_goals omega
    · refine ⟨2, r, 0, r, ?_, ?_, ?_, ?_, ?_, ?_, fun he => False.elim (by omega),
        ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, Or.inr ?_⟩
      all_goals omega
  have hm : r+4 ≤ m := by omega
  obtain ⟨a,b,k,al,ah,bl,bh,ap,bp,ak⟩ := ends r m u ub ut
  obtain ⟨c,d,l,cl,ch,dl,dh,cp,dp,ck⟩ := ends r m v vb vt
  have space := room r m a b c d k l u hm al bh cl dh ak ck ap four
  obtain ⟨z,zl,zh,zp,diff⟩ := offset a b c d k l m r al ah bl bh cl ch dl dh ak ck
  refine ⟨a,b,z,d,?_,al,ah,bl,bh,?_,fun he => False.elim (by omega),
    ?_,?_,?_,dl,dh,?_,ap,bp,zp.trans cp,dp,?_,diff⟩
  all_goals clear three four ak ck ap bp cp dp zp diff
  all_goals omega

end Thin.Fold
