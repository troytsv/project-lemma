module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext0896 : List Pos := [⟨9,[15,23,225,801,3105,28673]⟩,
  ⟨9,[15,23,225,801,3105]⟩,
  ⟨9,[15,51,85,897,3201,12417]⟩,
  ⟨3,[15,51,195]⟩]

theorem links0896 : Linked ext0896 rows0896 := by
  unfold rows0896
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,8,[6,6,2,2,2,2,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,3,1,1,1,1,1,1,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,6,2,2,2,2,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xfedcba98765432100154,
       0xfedcba98765423100158,
       0xfedcba98764532100164,
       0xfedcba98764523100168,
       0xfedcba98675432100194,
       0xfedcba98675423100198,
       0xfedcba986745321001a4,
       0xfedcba986745231001a8,
       0xfedcba89765432100254,
       0xfedcba89765423100258,
       0xfedcba89764532100264,
       0xfedcba89764523100268,
       0xfedcba89675432100294,
       0xfedcba89675423100298,
       0xfedcba896745321002a4,
       0xfedcba896745231002a8] (by decide +kernel)
  · exact via ⟨0,8,[6,6,2,2,2,2,2,2,2,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xfedcba98765432100154,
       0xfedcba98765423100158,
       0xfedcba98764532100164,
       0xfedcba98764523100168,
       0xfedcba98675432100194,
       0xfedcba98675423100198,
       0xfedcba986745321001a4,
       0xfedcba986745231001a8] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x5fedcba98765432100154,
       0x5fedcba98765423100158,
       0x5fedcba98764532100164,
       0x5fedcba98764523100168,
       0x5fedcba98675432100194,
       0x5fedcba98675423100198,
       0x5fedcba986745321001a4,
       0x5fedcba986745231001a8,
       0x5fedcba89765432100254,
       0x5fedcba89765423100258,
       0x5fedcba89764532100264,
       0x5fedcba89764523100268,
       0x5fedcba89675432100294,
       0x5fedcba89675423100298,
       0x5fedcba896745321002a4,
       0x5fedcba896745231002a8,
       0x5fedcb8a9765432100454,
       0x5fedcb8a9765423100458,
       0x5fedcb8a9764532100464,
       0x5fedcb8a9764523100468,
       0x5fedcb8a9675432100494,
       0x5fedcb8a9675423100498,
       0x5fedcb8a96745321004a4,
       0x5fedcb8a96745231004a8,
       0x4fedcba98765432100702,
       0x2fedcba98765432100b02,
       0x2fedcb9a8765432100d02,
       0x2fedcb98a765432100e02,
       0x2fedbca98765432101302,
       0x2fedbc9a8765432101502,
       0x2fedbc98a765432101602,
       0xfedcba98765432101902,
       0xfedcba89765432101a02,
       0xfedcb8a9765432101c02,
       0x2febdca98765432102302,
       0x2febdc9a8765432102502,
       0x2febdc98a765432102602,
       0xfecdba98765432102902,
       0xfecdba89765432102a02,
       0xfecdb8a9765432102c02,
       0xfecbda98765432103102,
       0xfecbda89765432103202,
       0xfecbd8a9765432103402,
       0x2fbedca98765432104302,
       0x2fbedc9a8765432104502,
       0x2fbedc98a765432104602,
       0xfcedba98765432104902,
       0xfcedba89765432104a02,
       0xfcedb8a9765432104c02,
       0xfcebda98765432105102,
       0xfcebda89765432105202,
       0xfcebd8a9765432105402,
       0xfcbeda98765432106102,
       0xfcbeda89765432106202,
       0xfcbed8a9765432106402,
       0x2bfedca98765432108302,
       0x2bfedc9a8765432108502,
       0x2bfedc98a765432108602,
       0xcfedba98765432108902,
       0xcfedba89765432108a02,
       0xcfedb8a9765432108c02,
       0xcfebda98765432109102,
       0xcfebda89765432109202,
       0xcfebd8a9765432109402,
       0xcfbeda9876543210a102,
       0xcfbeda8976543210a202,
       0xcfbed8a976543210a402,
       0xcbfeda9876543210c102,
       0xcbfeda8976543210c202,
       0xcbfed8a976543210c402] (by decide +kernel)
  · exact via ⟨0,5,[4,3,1,1,1,1,1,1,2,1,1,1,1,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[3,3,1,1,1,1,1,1,3,1,1,1,1,1,1,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xfedcba98765432100000] (by decide +kernel)
  · exact via ⟨0,6,[3,3,1,1,1,1,1,1,2,2,1,1,1,1,1,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[3,3,1,1,1,1,1,1,2,2,1,2,1,2,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xfedcba98765432100000] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0x2fedcba98765432100000,
       0xfedcba9876543210a801,
       0xfedbca9876543210b001,
       0xfdecba9876543210c801,
       0xfdebca9876543210d001] (by decide +kernel)
  · exact via ⟨0,6,[2,3,1,1,1,1,1,1,2,1,1,1,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xfedcba98765432100000] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0x8fedcba98765432100000,
       0x12fe654321dcba98702a01,
       0x12fe654231dcba98702c01,
       0x12fe645321dcba98703201,
       0x12fe645231dcba98703401,
       0x12f6e54321dcba98704a01,
       0x12f6e54231dcba98704c01,
       0x12f6e45321dcba98705201,
       0x12f6e45231dcba98705401,
       0x6fedcba98765432106101,
       0x2fedcba98765432106201,
       0x2fedcb9a8765432106401,
       0x2feda9cb8765432106801,
       0x2fed9acb8765432107001,
       0x126fe54321dcba98708a01,
       0x126fe54231dcba98708c01,
       0x126fe45321dcba98709201,
       0x126fe45231dcba98709401,
       0x6efdcba9876543210a101,
       0x2efdcba9876543210a201,
       0x2efdcb9a876543210a401,
       0x2efda9cb876543210a801,
       0x2efd9acb876543210b001,
       0x6edfcba9876543210c101,
       0x2edfcba9876543210c201,
       0x2edfcb9a876543210c401,
       0x2edfa9cb876543210c801,
       0x2edf9acb876543210d001,
       0xfedcba9876543210e001] (by decide +kernel)
  · exact via ⟨0,5,[3,3,1,1,1,1,1,1,1,1,1,1,1,1,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xfedcba98765432100000,
       0x12f4edc321ba9876504301,
       0x12f4edc231ba9876504501,
       0x12f4edc213ba9876504601,
       0x4faed9cb8765432104901,
       0x4faed9c8b765432104a01,
       0x4faed98cb765432104c01,
       0x4fae9dcb8765432105101,
       0x4fae9dc8b765432105201,
       0x4fae9d8cb765432105401,
       0x12f4321edcba9876505801,
       0x4fa9edcb8765432106101,
       0x4fa9edc8b765432106201,
       0x4fa9ed8cb765432106401,
       0x12f4231edcba9876506801,
       0x12f4213edcba9876507001,
       0x124fedc321ba9876508301,
       0x124fedc231ba9876508501,
       0x124fedc213ba9876508601,
       0x4afed9cb8765432108901,
       0x4afed9c8b765432108a01,
       0x4afed98cb765432108c01,
       0x4afe9dcb8765432109101,
       0x4afe9dc8b765432109201,
       0x4afe9d8cb765432109401,
       0x124f321edcba9876509801,
       0x4af9edcb876543210a101,
       0x4af9edc8b76543210a201,
       0x4af9ed8cb76543210a401,
       0x124f231edcba987650a801,
       0x124f213edcba987650b001,
       0x2cbfeda9876543210c101,
       0x2cbfeda8976543210c201,
       0x2cbfed8a976543210c401,
       0x2cba98fed76543210c801,
       0x2cba89fed76543210d001,
       0x2cb8a9fed76543210e001] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xcfedcba98765432100000,
       0x14fedc4321ba9876500b01,
       0x14fedc4231ba9876500d01,
       0x14fedc4213ba9876500e01,
       0x14fed4c321ba9876501301,
       0x14fed4c231ba9876501501,
       0x14fed4c213ba9876501601,
       0x2fedcba98765432101901,
       0x2fedcba89765432101a01,
       0x2fedcb8a9765432101c01,
       0x14fe4dc321ba9876502301,
       0x14fe4dc231ba9876502501,
       0x14fe4dc213ba9876502601,
       0x2fecdba98765432102901,
       0x2fecdba89765432102a01,
       0x2fecdb8a9765432102c01,
       0x2fecbda98765432103101,
       0x2fecbda89765432103201,
       0x2fecbd8a9765432103401,
       0xfedcba98765432103801,
       0x14f4edc321ba9876504301,
       0x14f4edc231ba9876504501,
       0x14f4edc213ba9876504601,
       0x2fcedba98765432104901,
       0x2fcedba89765432104a01,
       0x2fcedb8a9765432104c01,
       0x2fcebda98765432105101,
       0x2fcebda89765432105201,
       0x2fcebd8a9765432105401,
       0xfdecba98765432105801,
       0x2fcbeda98765432106101,
       0x2fcbeda89765432106201,
       0x2fcbed8a9765432106401,
       0xfdceba98765432106801,
       0xfdcbea98765432107001,
       0x144fedc321ba9876508301,
       0x144fedc231ba9876508501,
       0x144fedc213ba9876508601,
       0x2cfedba98765432108901,
       0x2cfedba89765432108a01,
       0x2cfedb8a9765432108c01,
       0x2cfebda98765432109101,
       0x2cfebda89765432109201,
       0x2cfebd8a9765432109401,
       0xdfecba98765432109801,
       0x2cfbeda9876543210a101,
       0x2cfbeda8976543210a201,
       0x2cfbed8a976543210a401,
       0xdfceba9876543210a801,
       0xdfcbea9876543210b001,
       0x2cbfeda9876543210c101,
       0x2cbfeda8976543210c201,
       0x2cbfed8a976543210c401,
       0xdcfeba9876543210c801,
       0xdcfbea9876543210d001,
       0xdcbfea9876543210e001] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0x17fedcba98765432100000,
       0xfedcba98765432100701,
       0xfedcab98765432100b01,
       0xfedca9b8765432100d01,
       0xfedca98b765432100e01,
       0xfedacb98765432101301,
       0xfedac9b8765432101501,
       0xfedac98b765432101601,
       0xfeda9cb8765432101901,
       0xfeda9c8b765432101a01,
       0xfeda98cb765432101c01,
       0xfeadcb98765432102301,
       0xfeadc9b8765432102501,
       0xfeadc98b765432102601,
       0xfead9cb8765432102901,
       0xfead9c8b765432102a01,
       0xfead98cb765432102c01,
       0xfea9dcb8765432103101,
       0xfea9dc8b765432103201,
       0xfea9d8cb765432103401,
       0xfea98dcb765432103801,
       0xfaedcb98765432104301,
       0xfaedc9b8765432104501,
       0xfaedc98b765432104601,
       0xfaed9cb8765432104901,
       0xfaed9c8b765432104a01,
       0xfaed98cb765432104c01,
       0xfae9dcb8765432105101,
       0xfae9dc8b765432105201,
       0xfae9d8cb765432105401,
       0xfae98dcb765432105801,
       0xfa9edcb8765432106101,
       0xfa9edc8b765432106201,
       0xfa9ed8cb765432106401,
       0xfa9e8dcb765432106801,
       0xfa98edcb765432107001,
       0xafedcb98765432108301,
       0xafedc9b8765432108501,
       0xafedc98b765432108601,
       0xafed9cb8765432108901,
       0xafed9c8b765432108a01,
       0xafed98cb765432108c01,
       0xafe9dcb8765432109101,
       0xafe9dc8b765432109201,
       0xafe9d8cb765432109401,
       0xafe98dcb765432109801,
       0xaf9edcb876543210a101,
       0xaf9edc8b76543210a201,
       0xaf9ed8cb76543210a401,
       0xaf9e8dcb76543210a801,
       0xaf98edcb76543210b001,
       0xa9fedcb876543210c101,
       0xa9fedc8b76543210c201,
       0xa9fed8cb76543210c401,
       0xa9fe8dcb76543210c801,
       0xa9f8edcb76543210d001,
       0xa98fedcb76543210e001] (by decide +kernel)
  · exact via ⟨0,5,[3,3,3,1,2,2,2,2,0,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,4,2,2,2,2,2,0,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,3,2,2,2,1,1,2,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,4,2,2,2,2,2,0,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,4,2,2,2,2,2,0,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,4,2,2,2,2,2,0,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,3,[1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xfedcba98765432100268,
       0xfedcb9a8765432100468,
       0xfedc9ba8765432100868,
       0xfed9cba8765432101068,
       0xfe9dcba8765432102068,
       0xf9edcba8765432104068,
       0x9fedcba8765432108068] (by decide +kernel)
  · exact via ⟨0,3,[1,1,1,1,1,1,1,1,1,1,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,4,2,2,2,2,2,0,0,0,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,4,2,0,2,2,2,2,2,0,0,0,0,0,0]⟩
      [] (by decide +kernel)

theorem merge0896
    (h0448 : Frontier rows0448)
    (h0864 : Frontier rows0864) : Frontier rows0896 := by
  refine extend ?_ links0896
  unfold ext0896
  refine put (fetch h0448 22 rfl) ?_
  refine put (fetch h0448 23 rfl) ?_
  refine put (fetch h0864 8 rfl) ?_
  refine put (fetch h0864 31 rfl) ?_
  exact noItems

end Eight.Table
