module

public import Lemma040.APIncoming
public import Lemma040.PJBookSmall
public import Lemma040.PJBookSix

@[expose] public section

set_option maxRecDepth 8192
set_option maxHeartbeats 7000000

namespace Cov.PreJoin.All
open Book

def w1x0 : List (Nat × Nat) := [(0,0xba9876543210fedc000f)]
theorem z1x0 : Incoming t0 t1 0 1 :=
  incoming b0 b1 (lo := 0) (ws := w1x0) (by decide +kernel)

theorem incoming1x0 : Incoming t0 t1 0 1 :=
  z1x0

def w2x0 : List (Nat × Nat) := [(0,0xedcf876543210ba91007),
    (0,0x1dcfe9876543210ba3003),
    (0,0x2cfeda9876543210b7001)]
theorem z2x0 : Incoming t1 t2 0 3 :=
  incoming b1 b2 (lo := 0) (ws := w2x0) (by decide +kernel)

theorem incoming2x0 : Incoming t1 t2 0 3 :=
  z2x0

def w3x0 : List (Nat × Nat) := [(0,0xca9bfed8765432101e00),
    (0,0x1d98bcfe76543210a1601),
    (0,0x2bafe9dc8765432103600),
    (1,0x3fedcba98765432103c00),
    (0,0x4fdcea9b6543210871203),
    (0,0x5fedcba95432108768007),
    (0,0x6f987dce6543210ba8203),
    (0,0x7fa98ced76543210b8601),
    (0,0x8fbae98d76543210c9201),
    (1,0x9efcdab87654321095401),
    (1,0xafedcba7654321098c003)]
theorem z3x0 : Incoming t2 t3 0 11 :=
  incoming b2 b3 (lo := 0) (ws := w3x0) (by decide +kernel)

theorem incoming3x0 : Incoming t2 t3 0 11 :=
  z3x0

def w4x0 : List (Nat × Nat) := [(1,0xfedcba89654321071501),
    (1,0x1fedcba98765432101700),
    (1,0x2efcdab89765432105500),
    (1,0x3fedcba98543210761803),
    (0,0x4fedcba96543210871803),
    (1,0x5efcdba87654321095801),
    (1,0x6fedcba89654321071901),
    (1,0x7efbacd79654321084501),
    (0,0x8fedcb9a7654321081a01),
    (0,0x9edfcb9a6543210872203),
    (0,0xaedfcba97654321082601),
    (4,0xbfecdb9a7854321061281),
    (1,0xcfeabdc87654321091c01),
    (4,0xdfecdba98743210651803),
    (1,0xefedcba98543210762803),
    (1,0xfefbadc76543210984803),
    (1,0x10fedcba7965432108c101),
    (1,0x11efdcba89543210764103),
    (2,0x12fecdba97654321081c01),
    (1,0x13ba9dfe8c765432101d00),
    (1,0x14bad9fe876543210c2c01),
    (4,0x159f87e65dc43210ba4803),
    (4,0x16af98e76cd543210b4881),
    (1,0x17a9f8e7cd6543210b2901),
    (1,0x18bf98ea7d6543210c4901),
    (5,0x19fedcba98762105438007),
    (5,0x1af987654dce3210ba8043),
    (5,0x1bfa98765ced43210b80c1),
    (5,0x1cf765bae98d43210c8241),
    (6,0x1dfedcba7654321098c003),
    (6,0x1efecdab87654321099401),
    (6,0x1ffedcba87943210658083),
    (6,0x20fa9876ced543210b8181),
    (7,0x21fedcb8a9654321078301),
    (8,0x22fedcab89654321078501),
    (6,0x23fb98ae76d543210c8481)]
theorem z4x0 : Incoming t3 t4 0 36 :=
  incoming b3 b4 (lo := 0) (ws := w4x0) (by decide +kernel)

theorem incoming4x0 : Incoming t3 t4 0 36 :=
  z4x0

def w5x0 : List (Nat × Nat) := [(11,0xfedcba987654321012c0),
    (11,0x1fedcba98764321051301),
    (3,0x2fedcab87654321093401),
    (12,0x3fecdba97654321081c01),
    (0,0x4feabcd86954321071881),
    (3,0x5efbacd79685432104540),
    (0,0x6fedcba7986543210c180),
    (0,0x7bf89ae7cd65432104580),
    (7,0x8fedcab89765432108580),
    (0,0x9fedcba9765432108c201),
    (0,0xaefcdab96854321074281),
    (3,0xbbfae986c7d5432105140),
    (7,0xcfedcab98654321078601),
    (2,0xdfedcba98654321071601),
    (0,0xefedcba98743210651803),
    (0,0xffecdab97854321061501),
    (1,0x1079dbcafe654321084301),
    (0,0x11efdcba98754321064181),
    (0,0x12efdcba98743210654203),
    (7,0x13fbea98cd754321068181),
    (1,0x14fedcba98543210761803),
    (2,0x15fedcba98543210761803),
    (2,0x16fedcba98654321071901),
    (1,0x17efdcba89543210764103),
    (2,0x18fedcba98543210768103),
    (13,0x19fedcba98765210431803),
    (3,0x1afecdba54983210761803),
    (5,0x1bfedcba98743210651803),
    (21,0x1cbfa9edc6587432104e00),
    (3,0x1defdcba89674321054141),
    (12,0x1eefbadc87654321094c01),
    (12,0x1fefbadc97654321084601),
    (17,0x20bfa9edc8765432104e00),
    (15,0x21fab9c8ed765432108b00),
    (5,0x22fedcba97854321061881),
    (7,0x23fedcba87654321092c01),
    (4,0x24edfcb9a7854321062281),
    (0,0x25efcdba87654321095801),
    (1,0x2687cbdaef654321091901),
    (9,0x27edfbc876a54321092881),
    (0,0x28a98f7ecbd65432101580),
    (12,0x29a9cefbd8765432101e00),
    (9,0x2afedbc876543210a98803),
    (5,0x2bfedcba97843210658083),
    (5,0x2cfedcba98754321068181),
    (9,0x2dfedcb87a965432108380),
    (6,0x2efedcba9765432108c201),
    (0,0x2fefbacd79654321084501)]
theorem z5x0 : Incoming t4 t5 0 48 :=
  incoming b4 b5 (lo := 0) (ws := w5x0) (by decide +kernel)

def w5x48 : List (Nat × Nat) := [(3,0x30efcdba79654321085101),
    (10,0x31b79dcfea654321082601),
    (6,0x32efdcba98743210654203),
    (19,0x33fedcab98654321071601),
    (7,0x34fedcba98743210658083),
    (9,0x35fedcb978a54321068281),
    (6,0x369b8cfae7d65432104680),
    (9,0x37fedcba59843210768403),
    (9,0x38fdecba68954321072481),
    (9,0x39fedcba68954321078481),
    (8,0x3aedfcba98654321072301),
    (8,0x3bedfcba98543210762403),
    (0,0x3cfea9cd8b76543210c500),
    (3,0x3dfecda98b76543210d100),
    (9,0x3efdecb8a765432109a201),
    (9,0x3ffdecba97854321062281),
    (9,0x40fdecba98743210652403),
    (9,0x41edfcba97654321082601),
    (9,0x42fedcba98743210658203),
    (0,0x43a98f7ed6c543210b1601),
    (3,0x44fea9dc876543210bc801),
    (11,0x45a9f87e6d5c43210b2501),
    (0,0x46cfa9ed876543210b4c01),
    (0,0x47bf9ade87c65432104c80),
    (3,0x48efbadc76543210984803),
    (13,0x49fedca9876543210be001),
    (3,0x4acfeda9876543210b7001),
    (17,0x4ba9f8e7dc6543210b2a01),
    (3,0x4ccfedab98765432107400),
    (3,0x4dbfdea9768c5432107040),
    (11,0x4efedcba98763210542803),
    (0,0x4fbf89aed67543210c4601),
    (7,0x50fbea87dc654321098301),
    (11,0x518ad7f96bec54321028c0),
    (0,0x52be89afd7c65432104680),
    (12,0x53cea9fdb8765432104e00),
    (17,0x54fea9dc876543210bc801),
    (7,0x55fbea98dc543210768203),
    (6,0x56a9bfd8c7e65432103480),
    (6,0x57cedfa798b65432105180),
    (12,0x58a9fb8de76543210c2601),
    (15,0x59febadc98543210768803),
    (15,0x5afebadc89654321074901),
    (15,0x5bfebadc87654321098c01),
    (15,0x5cfedcba89654321078901),
    (14,0x5defdcba89674321054141),
    (11,0x5e7bd6e95fa843210c2901),
    (9,0x5fdcf9eb876543210a2c01)]
theorem z5x48 : Incoming t4 t5 48 96 :=
  incoming b4 b5 (lo := 48) (ws := w5x48) (by decide +kernel)

def w5x96 : List (Nat × Nat) := [(13,0x607bd6f54ae983210c2881),
    (20,0x61fedcab97854321062481),
    (17,0x62fedcba86794321058141),
    (17,0x63fedcba94873210658203),
    (16,0x64fedcba98754321062a01),
    (24,0x65fedcba98754321062a01),
    (16,0x66efdcba98743210654083),
    (11,0x6798db7f6e5c43210a1501),
    (13,0x68dfec98b76543210a6201),
    (13,0x6998dbf7654ce3210a1821),
    (1,0x6aab7d9fce654321084501),
    (6,0x6bcedfa6b7954321085201),
    (6,0x6cab7df9c6e54321084881),
    (14,0x6dabd7f965ce4321084841),
    (7,0x6edcb9fe8a765432102d00),
    (0,0x6fba8def97c65432101c80),
    (3,0x70ba8dfe769c5432101c40),
    (3,0x71baef9d768c5432103440),
    (0,0x72ba9def867543210c1c01),
    (3,0x73ba9dfe658743210c1c01),
    (1,0x74dc7befa9654321081c01),
    (6,0x75ab9fe8d6c54321074281),
    (6,0x76dcfeb7a9854321063401),
    (4,0x77a9bfe78dc65432102380),
    (21,0x78fedcba7654321098c003),
    (14,0x7976f5e4dcba3210982803),
    (4,0x7a765fedcba43210981803),
    (13,0x7b98f7e6543dc210ba2803),
    (21,0x7cfea9cd876543210bc401),
    (3,0x7da98fe765cd43210b1841),
    (3,0x7ebf89ea657d43210c4841),
    (21,0x7fefdcba94387210654203),
    (13,0x80a9f8e7654cd3210b2821),
    (3,0x81cfa9ed876543210b4c01),
    (17,0x82fa9876e5cd43210b8241),
    (15,0x83fbea98cd574321068141),
    (3,0x84bf9aed768c5432104c40),
    (9,0x85fdc9e867b543210a8881),
    (7,0x86fab98ced765432108700),
    (21,0x87af9876e54cd3210b4221),
    (22,0x88efdcba65894321074441),
    (15,0x89fba9ed8c765432108d00),
    (17,0x8afba9ed867c5432108c40),
    (13,0x8b8ae7f659cbd4321028a0),
    (6,0x8ca97efbd6c54321081c01),
    (17,0x8dfcabed98765432109c00),
    (3,0x8ebe89fa76dc54321048c0),
    (0,0x8fba9fe87dc65432101980)]
theorem z5x96 : Incoming t4 t5 96 144 :=
  incoming b4 b5 (lo := 96) (ws := w5x96) (by decide +kernel)

def w5x144 : List (Nat × Nat) := [(0,0x90ba9fe8d76543210c1a01),
    (3,0x91ba9fe87d6543210c1901),
    (0,0x92bfa987edc65432104380),
    (7,0x93edcfb7a6954321081a01),
    (6,0x94dea8fcb9754321064601),
    (7,0x95edcf98b7a65432101680),
    (9,0x96fba98ed76543210c8601),
    (6,0x97dea8fcb9743210654803),
    (12,0x98edfc6b5a943210872403),
    (14,0x99deb6fca9873210544803),
    (12,0x9aedfc7b69a54321082481),
    (15,0x9bedfcb7659a4321082841),
    (15,0x9cbaf9ed876543210c2c01),
    (25,0x9dfedcba98765432108007),
    (25,0x9ef987654321dce0ba800b),
    (25,0x9ffa98765432ced10b8019),
    (25,0xa0f765432bae98d10c8049),
    (26,0xa1fedcba7654321098c003),
    (26,0xa2fedcba43287910658013),
    (25,0xa3f876543a9cbed2108058),
    (26,0xa4fecdab87654321099401),
    (26,0xa5fea9cd876543210bc401),
    (26,0xa6fa9876543ced210b8031),
    (26,0xa7fb98ae54376d210c8411),
    (26,0xa8fcabed98765432109c00),
    (27,0xa9fedcb6548a9321078061),
    (26,0xaafb87ae6549dc32108430),
    (28,0xabfedcab89654321078501),
    (26,0xacfba9ed65487c32108c10),
    (29,0xadfedcba98657210438023),
    (29,0xaefedcba98576321048061),
    (28,0xaffab98ced765432108700),
    (30,0xb0fedcba97683210548043),
    (30,0xb1fedcba968743210580c1),
    (35,0xb2fedcba89674321058141),
    (28,0xb3fab9768e54d3210c8121),
    (26,0xb4fba98765e43d210c8091),
    (27,0xb5fba9876e54d3210c8121)]
theorem z5x144 : Incoming t4 t5 144 182 :=
  incoming b4 b5 (lo := 144) (ws := w5x144) (by decide +kernel)

theorem incoming5x0 : Incoming t4 t5 0 182 :=
  (meld (meld z5x0 z5x48) (meld z5x96 z5x144))

end Cov.PreJoin.All
