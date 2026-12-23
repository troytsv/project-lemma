module

public import Lemma031.Rank47

@[expose] public section

open Finset
namespace Stars15.Wide

private def graphScore (a b c d : Edge) :=
  16*extra a b + 8*extra a c + 4*extra a d + 3*extra b c + 2*extra b d + extra c d

private theorem best47 (A : Family) (five : A.card = 5) :
    ∃ a b c d e : Edge, A = {a,b,c,d,e} ∧ [a,b,c,d,e].Nodup ∧
      ∀ i j k l m : Edge, A = {i,j,k,l,m} → graphScore i j k l ≤ graphScore a b c d := by
  let T := (A ×ˢ A ×ˢ A ×ˢ A ×ˢ A).filter
    (fun t => A = {t.1,t.2.1,t.2.2.1,t.2.2.2.1,t.2.2.2.2})
  have member (a b c d e : Edge) (h : A = {a,b,c,d,e}) : (a,b,c,d,e) ∈ T :=
    by simp [T,h]
  have live : T.Nonempty := by
    obtain ⟨a,B,_,h,f⟩ := card_eq_succ.mp five
    obtain ⟨b,C,_,i,g⟩ := card_eq_succ.mp f
    obtain ⟨c,D,_,j,k⟩ := card_eq_succ.mp g
    obtain ⟨d,E,_,l,m⟩ := card_eq_succ.mp k
    obtain ⟨e,v⟩ := card_eq_one.mp m
    exact ⟨_,member a b c d e (by rw [← h,← i,← j,← l,v])⟩
  obtain ⟨⟨a,b,c,d,e⟩,inT,maximal⟩ :=
    exists_max_image T (fun t => graphScore t.1 t.2.1 t.2.2.1 t.2.2.2.1) live
  have set : A = {a,b,c,d,e} := (mem_filter.mp inT).2
  refine ⟨a,b,c,d,e,set,?_,fun i j k l m h => maximal _ (member i j k l m h)⟩
  change (([a,b,c,d,e] : List Edge) : Multiset Edge).Nodup
  apply Multiset.toFinset_card_eq_card_iff_nodup.mp
  change [a,b,c,d,e].toFinset.card = [a,b,c,d,e].length
  rw [set] at five
  simpa using five

private theorem graph_symm (i j : Edge) : extra i j = extra j i := by
  by_cases h : i = j
  · rw [h]
  simp [extra,h,Ne.symm h,inter_comm]

private theorem graph_total (a b c d e : Edge) (nd : [a,b,c,d,e].Nodup)
    (six : ordered {a,b,c,d,e} = 6) :
    extra a b + extra a c + extra a d + extra a e + extra b c + extra b d + extra b e + extra c d + extra c e + extra d e = 3 := by
  obtain ⟨h1,r1⟩ := List.nodup_cons.mp nd
  obtain ⟨h2,r2⟩ := List.nodup_cons.mp r1
  obtain ⟨h3,r3⟩ := List.nodup_cons.mp r2
  have na : a ∉ ({b,c,d,e} : Family) := by simpa using h1
  have nb : b ∉ ({c,d,e} : Family) := by simpa using h2
  have nc : c ∉ ({d,e} : Family) := by simpa using h3
  have ne : d ≠ e := by simpa using r3
  have loop (v : Edge) : extra v v = 0 := by simp [extra]
  simp only [ordered,sum_insert na,sum_insert nb,sum_insert nc,sum_pair ne,loop,graph_symm] at six
  omega

/-- Every five-vertex multigraph with three undirected units has a labelling
of one of the seven indicated forms. The individual weights count extra
intersections between two original sets. -/
theorem graph47 (A : Family) (five : A.card = 5) (three : ordered A = 6) :
    ∃ a b c d e : Edge, A = {a,b,c,d,e} ∧ [a,b,c,d,e].Nodup ∧ Seven47 a b c d e := by
  obtain ⟨a,b,c,d,e,set,nd,best⟩ := best47 A five
  rw [set] at three
  refine ⟨a,b,c,d,e,set,nd,?_⟩
  unfold Seven47
  refine rank47 (extra a b) (extra a c) (extra a d) (extra a e) (extra b c) (extra b d) (extra b e) (extra c d) (extra c e) (extra d e)
    (graph_total a b c d e nd three) ?_ ?_ ?_ ?_ ?_ ?_
  · simpa only [graphScore,graph_symm] using best a c b d e
      (by rw [set]; ext; simp [or_left_comm])
  · simpa only [graphScore,graph_symm] using best a b d c e
      (by rw [set]; ext; simp [or_left_comm])
  · simpa only [graphScore,graph_symm] using best b a c d e
      (by rw [set]; ext; simp [or_left_comm])
  · simpa only [graphScore,graph_symm] using best a b c e d
      (by rw [set]; ext; simp [or_comm])
  · simpa only [graphScore,graph_symm] using best a b d e c
      (by rw [set]; ext; simp [or_left_comm,or_comm])
  · simpa only [graphScore,graph_symm] using best c d a e b
      (by rw [set]; ext; simp [or_left_comm,or_comm])

end Stars15.Wide
