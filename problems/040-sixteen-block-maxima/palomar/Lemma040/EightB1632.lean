module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext1632 : List Pos := [⟨3,[15,51,197,338,408,804]⟩,
  ⟨13,[15,51,197,344,804,1410,664]⟩]

theorem links1632 : Linked ext1632 rows1632 := by
  unfold rows1632
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,6,[4,4,2,2,2,2,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,1,1,1,1,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,1,1,1,1,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,1,1,2,2,1,1,2,0,1,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x2fedcba9876543210009c,
       0x2fedcba987645231000ac,
       0x2fedcba987632541000b4,
       0x2fedcba987623451000b8,
       0x2fedcba9786543210011c,
       0x2fedcba9786452310012c,
       0x2fedcba97863254100134,
       0x2fedcba97862345100138,
       0x1fedcba98765432100198,
       0x1fedcba987645231001a4,
       0xfedcba98765432100498,
       0xfedcba987645231004a4,
       0xfedcba97865432100518,
       0xfedcba97864523100524,
       0xfedcab98765432100898,
       0xfedcab987645231008a4,
       0xfedcab97865432100918,
       0xfedcab97864523100924,
       0xfedacb98765432101098,
       0xfedacb987645231010a4,
       0xfedacb97865432101118,
       0xfedacb97864523101124,
       0xfeadcb98765432102098,
       0xfeadcb987645231020a4,
       0xfeadcb97865432102118,
       0xfeadcb97864523102124,
       0xfaedcb98765432104098,
       0xfaedcb987645231040a4,
       0xfaedcb97865432104118,
       0xfaedcb97864523104124,
       0xafedcb98765432108098,
       0xafedcb987645231080a4,
       0xafedcb97865432108118,
       0xafedcb97864523108124] (by decide +kernel)
  · exact via ⟨0,4,[1,1,1,2,2,1,1,2,0,1,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,1,1,2,2,1,1,0,2,1,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,1,1,2,2,1,1,2,0,1,0,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x3fedcba9876543210009c,
       0x3fedcba987645231000ac,
       0x3fedcba987632541000b4,
       0x3fedcba987623451000b8,
       0x2fedcba98765432100198,
       0x2fedcba987645231001a4,
       0x2fedcb86a795432010498,
       0x2fedcb86a7945230104a4,
       0x1fedcba98765432100518,
       0x1fedcba98764523100524,
       0xfedcba98765432100898,
       0xfedcba987645231008a4,
       0xfedbca98765432101098,
       0xfedbca987645231010a4,
       0xfebdca98765432102098,
       0xfebdca987645231020a4,
       0xfbedca98765432104098,
       0xfbedca987645231040a4,
       0xbfedca98765432108098,
       0xbfedca987645231080a4] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xcfedcba9876543210009a,
       0xbfedcba9876543210009c,
       0xcfedcba987632541000a6,
       0xbfedcba987645231000ac,
       0xbfedcba987632541000b4,
       0xbfedcba987623451000b8,
       0xcfedcba9786543210011a,
       0xbfedcba9786543210011c,
       0xcfedcba97863254100126,
       0xbfedcba9786452310012c,
       0xbfedcba97863254100134,
       0xbfedcba97862345100138,
       0xafedcba98765432100198,
       0xafedcba987645231001a4,
       0x15fedcba49587631020286,
       0x15fedcba4958671302028a,
       0x15fedcba49583176020292,
       0xcfedcba18705342960298,
       0x15fedcba495813670202a2,
       0xcfedcba187035249602a4,
       0x15fedcba45987631020306,
       0x15fedcba4598671302030a,
       0x15fedcba45983176020312,
       0xcfedcba17805342960318,
       0x15fedcba45981367020322,
       0xcfedcba17803524960324,
       0x6fedcba98765432100382,
       0x5fedcba98765432100498,
       0x5fedcba987645231004a4,
       0x5fedcba97865432100518,
       0x5fedcba97864523100524,
       0xfedcba98765432100682,
       0xfedcba97865432100702,
       0x5fedcab98765432100898,
       0x5fedcab987645231008a4,
       0x5fedcab97865432100918,
       0x5fedcab97864523100924,
       0xfedcab98765432100a82,
       0xfedcab97865432100b02,
       0x5fedacb98765432101098,
       0x5fedacb987645231010a4,
       0x5fedacb97865432101118,
       0x5fedacb97864523101124,
       0xfedacb98765432101282,
       0xfedacb97865432101302,
       0x5feadcb98765432102098,
       0x5feadcb987645231020a4,
       0x5feadcb97865432102118,
       0x5feadcb97864523102124,
       0xfeadcb98765432102282,
       0xfeadcb97865432102302,
       0x5faedcb98765432104098,
       0x5faedcb987645231040a4,
       0x5faedcb97865432104118,
       0x5faedcb97864523104124,
       0xfaedcb98765432104282,
       0xfaedcb97865432104302,
       0x5afedcb98765432108098,
       0x5afedcb987645231080a4,
       0x5afedcb97865432108118,
       0x5afedcb97864523108124,
       0xafedcb98765432108282,
       0xafedcb97865432108302] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,1,1,1,1,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[1,1,1,2,2,1,2,1,0,1,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,0,2,0,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[0,0,0,0,0,0,2,2,2,1,1,1,1,1,1,2]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,0,3,3,3,3,3,0,0,3,3]⟩
      [0xfedcba98765432103900] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x1efedcb69a784532010486,
       0x1efedcb69a783245010492,
       0xffedcb52a439160870494,
       0x2fedcba98765432100682,
       0x54321be78fad9c060702] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x154321d7c06bfe8a90518,
       0x154321d7c06e8bfa90524] (by decide +kernel)
  · exact via ⟨0,6,[4,4,2,2,2,2,2,2,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)

theorem merge1632
    (h0928 : Frontier rows0928)
    (h0960 : Frontier rows0960) : Frontier rows1632 := by
  refine extend ?_ links1632
  unfold ext1632
  refine put (fetch h0928 1 rfl) ?_
  refine put (fetch h0960 12 rfl) ?_
  exact noItems

end Eight.Table
