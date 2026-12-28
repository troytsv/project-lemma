module

public import Lemma040.EightTable

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

def ext0448 : List Pos := [⟨15,[32976,32992,36096,36352,61440,5185,9282,17476]⟩,
  ⟨9,[15,23,225,353,3585,12801,21505]⟩,
  ⟨9,[15,23,225,353,3585,12801,49665]⟩]

theorem links0448 : Linked ext0448 rows0448 := by
  unfold rows0448
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, True.intro⟩
  · exact via ⟨0,8,[6,4,4,2,2,3,3,2,2,1,1,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,2,2,1,1,4,4,2,4,2,2,0,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,0,0,0,2,2,2,4,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x2fedcba98765432100198,
       0x2fedcba76985432100258,
       0x2fedcb7a6958432100438,
       0x1fedcba98765432100682,
       0x1fedcba98765431200684,
       0xfedcba98765432100982,
       0xfedcba98765431200984,
       0xfedcba76985432100a42,
       0xfedcba76985431200a44,
       0xfedcb7a6958432100c22,
       0xfedcb7a6958431200c24,
       0xfedbca98765432101182,
       0xfedbca98765431201184,
       0xfedbca76985432101242,
       0xfedbca76985431201244,
       0xfedbc7a6958432101422,
       0xfedbc7a6958431201424,
       0xfebdca98765432102182,
       0xfebdca98765431202184,
       0xfebdca76985432102242,
       0xfebdca76985431202244,
       0xfebdc7a6958432102422,
       0xfebdc7a6958431202424,
       0xfbedca98765432104182,
       0xfbedca98765431204184,
       0xfbedca76985432104242,
       0xfbedca76985431204244,
       0xfbedc7a6958432104422,
       0xfbedc7a6958431204424,
       0xbfedca98765432108182,
       0xbfedca98765431208184,
       0xbfedca76985432108242,
       0xbfedca76985431208244,
       0xbfedc7a6958432108422,
       0xbfedc7a6958431208424] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,2,2,1,2,1,1,1,1,1,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[3,2,2,1,1,2,2,1,2,1,1,2,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xfedcba98765432100000] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0x2fedcba98765432100000,
       0x8f8765edcba9432105801,
       0x8f8675edcba9432106801,
       0x8f8657edcba9432107001,
       0x88f765edcba9432109801,
       0x88f675edcba943210a801,
       0x88f657edcba943210b001,
       0xfedcba9876543210c801,
       0xfedbca9876543210d001,
       0xfebdca9876543210e001] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0x4fedcba98765432100000,
       0xfedcba98765432103801,
       0xfdecba98765432105801,
       0xfdceba98765432106801,
       0xfdcbea98765432107001,
       0xdfecba98765432109801,
       0xdfceba9876543210a801,
       0xdfcbea9876543210b001,
       0xdcfeba9876543210c801,
       0xdcfbea9876543210d001,
       0xdcbfea9876543210e001] (by decide +kernel)
  · exact via ⟨0,8,[6,2,2,1,1,6,2,2,2,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,2,2,0,0,0,0,0,0,2,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,2,2,1,1,6,2,2,2,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,4,4,2,2,2,0,0,0,0,0,0,2,2,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,1,1,2,0,0,0,0,0,0,2,2,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,4,[2,2,2,2,2,2,0,0,0,0,0,0,0,0,2,0]⟩
      [] (by decide +kernel)
  · exact via ⟨1,1,[0,0,0,0,0,0,6,6,0,0,0,0,0,0,0,0]⟩
      [0xf6a2e1d0c7f54398b1540,
       0xf6a2e1dc07f54398b1640,
       0xf6a2ed10c7f54398b1940,
       0xf6a2ed1c07f54398b1a40,
       0xf6ae21d0c7f54398b2540,
       0xf6ae21dc07f54398b2640,
       0xf6ae2d10c7f54398b2940,
       0xf6ae2d1c07f54398b2a40] (by decide +kernel)
  · exact via ⟨0,5,[3,1,1,0,0,4,1,1,1,1,1,1,2,1,1,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,2,0,0,0,4,1,1,1,1,1,1,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[3,1,1,0,0,3,1,1,1,1,1,1,1,1,1,1]⟩
      [] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0x7fedcba98765432100542,
       0x7fedcba98675432100582,
       0x7fedcba89765432100642,
       0x7fedcba89675432100682,
       0x7fedcab98765432100942,
       0x7fedcab98675432100982,
       0x7fedcab89765432100a42,
       0x7fedcab89675432100a82,
       0x6fedcba98765432101038,
       0x6fecdba98765432102038,
       0x5fedcba98765432103024,
       0x4fedcba98765432104038,
       0x33210dcba98e5476f5022,
       0x2fedcba98765432105024,
       0x33201dcba98e5476f6022,
       0x2fecdba98765432106024,
       0x4efdcba98765432108038,
       0x32310dcba98e5476f9022,
       0x2efdcba98765432109024,
       0x32301dcba98e5476fa022,
       0x2efcdba9876543210a024,
       0x1fedcba9876543210c022,
       0xfedcba9876543210c024] (by decide +kernel)
  · exact via ⟨0,5,[1,1,1,1,1,1,1,1,1,1,1,1,1,1,1,1]⟩
      [0xafedcba98765432100542,
       0xafedcba98765431200544,
       0xafedcba98675432100582,
       0xafedcba98675431200584,
       0xafedcba89765432100642,
       0xafedcba89765431200644,
       0xafedcba89675432100682,
       0xafedcba89675431200684,
       0xafedcab98765432100942,
       0xafedcab98765431200944,
       0xafedcab98675432100982,
       0xafedcab98675431200984,
       0xafedcab89765432100a42,
       0xafedcab89765431200a44,
       0xafedcab89675432100a82,
       0xafedcab89675431200a84,
       0x9fedcba98765432101038,
       0x9fecdba98765432102038,
       0xfedcba98765432103022,
       0xfedcba98765431203024,
       0x9fcedba98765432104038,
       0xfdecba98765432105022,
       0xfdecba98765431205024,
       0xfdceba98765432106022,
       0xfdceba98765431206024,
       0x9cfedba98765432108038,
       0xdfecba98765432109022,
       0xdfecba98765431209024,
       0xdfceba9876543210a022,
       0xdfceba9876543120a024,
       0xdcfeba9876543210c022,
       0xdcfeba9876543120c024] (by decide +kernel)
  · exact via ⟨0,6,[3,2,2,1,1,3,1,1,1,1,1,1,1,1,1,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0xfedcba98765432100000,
       0x188765fedcba943210b001,
       0x188675fedcba943210d001,
       0x188657fedcba943210e001] (by decide +kernel)
  · exact via ⟨0,0,[]⟩
      [0x2fedcba98765432100000,
       0xfedcba98765432107001,
       0xefdcba9876543210b001,
       0xedfcba9876543210d001,
       0xedcfba9876543210e001] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,2,3,2,1,2,2,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,3,2,1,2,2,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,2,2,1,1,3,3,1,2,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,2,2,1,1,4,4,2,2,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,2,3,2,1,2,2,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,8,[6,4,4,2,2,3,2,1,2,2,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,6,[4,2,2,1,1,3,2,1,2,2,1,1,0,0,0,0]⟩
      [] (by decide +kernel)
  · exact via ⟨0,7,[5,2,2,1,1,3,3,1,2,2,2,2,0,0,0,0]⟩
      [] (by decide +kernel)

theorem merge0448
    (h0192 : Frontier rows0192)
    (h0224 : Frontier rows0224) : Frontier rows0448 := by
  refine extend ?_ links0448
  unfold ext0448
  refine put (fetch h0192 11 rfl) ?_
  refine put (fetch h0224 8 rfl) ?_
  refine put (fetch h0224 10 rfl) ?_
  exact noItems

end Eight.Table
