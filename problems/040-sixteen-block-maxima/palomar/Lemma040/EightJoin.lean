module

public import Lemma040.EightB0000
public import Lemma040.EightB0032
public import Lemma040.EightB0064
public import Lemma040.EightB0096
public import Lemma040.EightB0128
public import Lemma040.EightB0160
public import Lemma040.EightB0192
public import Lemma040.EightB0224
public import Lemma040.EightB0256
public import Lemma040.EightB0288
public import Lemma040.EightB0320
public import Lemma040.EightB0352
public import Lemma040.EightB0384
public import Lemma040.EightB0416
public import Lemma040.EightB0448
public import Lemma040.EightB0480
public import Lemma040.EightB0512
public import Lemma040.EightB0544
public import Lemma040.EightB0576
public import Lemma040.EightB0608
public import Lemma040.EightB0640
public import Lemma040.EightB0672
public import Lemma040.EightB0704
public import Lemma040.EightB0736
public import Lemma040.EightB0768
public import Lemma040.EightB0800
public import Lemma040.EightB0832
public import Lemma040.EightB0864
public import Lemma040.EightB0896
public import Lemma040.EightB0928
public import Lemma040.EightB0960
public import Lemma040.EightB0992
public import Lemma040.EightB1024
public import Lemma040.EightB1056
public import Lemma040.EightB1088
public import Lemma040.EightB1120
public import Lemma040.EightB1152
public import Lemma040.EightB1184
public import Lemma040.EightB1216
public import Lemma040.EightB1248
public import Lemma040.EightB1280
public import Lemma040.EightB1312
public import Lemma040.EightB1344
public import Lemma040.EightB1376
public import Lemma040.EightB1408
public import Lemma040.EightB1440
public import Lemma040.EightB1472
public import Lemma040.EightB1504
public import Lemma040.EightB1536
public import Lemma040.EightB1568
public import Lemma040.EightB1600
public import Lemma040.EightB1632
public import Lemma040.EightB1664
public import Lemma040.EightB1696
public import Lemma040.EightB1728
public import Lemma040.EightB1760
public import Lemma040.EightB1792
public import Lemma040.EightB1824
public import Lemma040.EightB1856
public import Lemma040.EightB1888
public import Lemma040.EightB1920
public import Lemma040.EightB1952
public import Lemma040.EightB1984
public import Lemma040.EightB2016
public import Lemma040.EightB2048
public import Lemma040.EightB2080
public import Lemma040.EightB2112
public import Lemma040.EightB2144
public import Lemma040.EightB2176
public import Lemma040.EightB2208
public import Lemma040.EightB2240
public import Lemma040.EightB2272
public import Lemma040.EightB2304
public import Lemma040.EightB2336
public import Lemma040.EightB2368
public import Lemma040.EightB2400
public import Lemma040.EightB2432
public import Lemma040.EightB2464
public import Lemma040.EightB2496
public import Lemma040.EightB2528
public import Lemma040.EightB2560
public import Lemma040.EightB2592

@[expose] public section

namespace Eight.Table
set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 12000000

theorem h0000 : Frontier rows0000 :=
  merge0000

theorem h0032 : Frontier rows0032 :=
  merge0032

theorem h0064 : Frontier rows0064 :=
  merge0064 h0032

theorem h0096 : Frontier rows0096 :=
  merge0096 h0064

theorem h0128 : Frontier rows0128 :=
  merge0128 h0096

theorem h0160 : Frontier rows0160 :=
  merge0160 h0064 h0096 h0128

theorem h0192 : Frontier rows0192 :=
  merge0192 h0064 h0096 h0128 h0160

theorem h0224 : Frontier rows0224 :=
  merge0224 h0064 h0096 h0128 h0160 h0192

theorem h0256 : Frontier rows0256 :=
  merge0256

theorem h0288 : Frontier rows0288 :=
  merge0288 h0032 h0256

theorem h0320 : Frontier rows0320 :=
  merge0320 h0032 h0224 h0256 h0288

theorem h0352 : Frontier rows0352 :=
  merge0352 h0032 h0224 h0256 h0288 h0320

theorem h0384 : Frontier rows0384 :=
  merge0384 h0032 h0064 h0256 h0288 h0320 h0352

theorem h0416 : Frontier rows0416 :=
  merge0416 h0032 h0064 h0224 h0256 h0288 h0320 h0352 h0384

theorem h0448 : Frontier rows0448 :=
  merge0448 h0192 h0224

theorem h0480 : Frontier rows0480 :=
  merge0480

theorem h0512 : Frontier rows0512 :=
  merge0512 h0096 h0160 h0192 h0448 h0480

theorem h0544 : Frontier rows0544 :=
  merge0544 h0224 h0512

theorem h0576 : Frontier rows0576 :=
  merge0576 h0544

theorem h0608 : Frontier rows0608 :=
  merge0608 h0096 h0128 h0160 h0192 h0544 h0576

theorem h0640 : Frontier rows0640 :=
  merge0640 h0160 h0192 h0512 h0544 h0576 h0608

theorem h0672 : Frontier rows0672 :=
  merge0672 h0160 h0192 h0480 h0512 h0608 h0640

theorem h0704 : Frontier rows0704 :=
  merge0704 h0224 h0256 h0288 h0416 h0448 h0544 h0608 h0640 h0672

theorem h0736 : Frontier rows0736 :=
  merge0736 h0032 h0256 h0288 h0320 h0384 h0416 h0704

theorem h0768 : Frontier rows0768 :=
  merge0768 h0032 h0064 h0288 h0320 h0384 h0416 h0704 h0736

theorem h0800 : Frontier rows0800 :=
  merge0800 h0128 h0512 h0640 h0768

theorem h0832 : Frontier rows0832 :=
  merge0832 h0000 h0192 h0224 h0512 h0544 h0640 h0704 h0768 h0800

theorem h0864 : Frontier rows0864 :=
  merge0864 h0000 h0448 h0832

theorem h0896 : Frontier rows0896 :=
  merge0896 h0448 h0864

theorem h0928 : Frontier rows0928 :=
  merge0928 h0896

theorem h0960 : Frontier rows0960 :=
  merge0960 h0000 h0896 h0928

theorem h0992 : Frontier rows0992 :=
  merge0992 h0224 h0256 h0896 h0928 h0960

theorem h1024 : Frontier rows1024 :=
  merge1024 h0160 h0288 h0992

theorem h1056 : Frontier rows1056 :=
  merge1056 h0512 h0544 h0864 h0896 h1024

theorem h1088 : Frontier rows1088 :=
  merge1088 h0256 h0288 h1056

theorem h1120 : Frontier rows1120 :=
  merge1120 h1056 h1088

theorem h1152 : Frontier rows1152 :=
  merge1152 h0256 h1088 h1120

theorem h1184 : Frontier rows1184 :=
  merge1184 h0224 h0288 h0320 h1056 h1088 h1120 h1152

theorem h1216 : Frontier rows1216 :=
  merge1216 h0544 h1056 h1120 h1184

theorem h1248 : Frontier rows1248 :=
  merge1248 h0672 h1216

theorem h1280 : Frontier rows1280 :=
  merge1280 h0512 h0544 h0672 h1216 h1248

theorem h1312 : Frontier rows1312 :=
  merge1312 h1280

theorem h1344 : Frontier rows1344 :=
  merge1344 h0160 h0608 h0672 h1280 h1312

theorem h1376 : Frontier rows1376 :=
  merge1376 h0544 h0672 h0864 h1216 h1280 h1312 h1344

theorem h1408 : Frontier rows1408 :=
  merge1408

theorem h1440 : Frontier rows1440 :=
  merge1440 h0288 h0704 h1088 h1120 h1408

theorem h1472 : Frontier rows1472 :=
  merge1472 h0320 h1120 h1184 h1376 h1408 h1440

theorem h1504 : Frontier rows1504 :=
  merge1504 h0288 h0320 h0352 h0416 h1088 h1184 h1376 h1408 h1440 h1472

theorem h1536 : Frontier rows1536 :=
  merge1536 h0672 h1344 h1504

theorem h1568 : Frontier rows1568 :=
  merge1568 h0512 h0672 h1056 h1280 h1344 h1504 h1536

theorem h1600 : Frontier rows1600 :=
  merge1600 h0544 h0864 h0896 h0992 h1056 h1280 h1376 h1504 h1536 h1568

theorem h1632 : Frontier rows1632 :=
  merge1632 h0928 h0960

theorem h1664 : Frontier rows1664 :=
  merge1664 h0000 h0864 h0928 h0960 h1632

theorem h1696 : Frontier rows1696 :=
  merge1696 h0000 h0832 h0864 h0896 h0928 h0960 h0992 h1600 h1632 h1664

theorem h1728 : Frontier rows1728 :=
  merge1728 h0416 h1152 h1408 h1472 h1504

theorem h1760 : Frontier rows1760 :=
  merge1760 h0352 h0416 h1024 h1088 h1120 h1152 h1184 h1440 h1472 h1504 h1696 h1728

theorem h1792 : Frontier rows1792 :=
  merge1792 h0416 h0544 h0576 h0608 h0640 h1184 h1504 h1536 h1568 h1696 h1760

theorem h1824 : Frontier rows1824 :=
  merge1824 h0672 h0704 h0864 h0896 h1280 h1344 h1376 h1536 h1568 h1600 h1792

theorem h1856 : Frontier rows1856 :=
  merge1856 h0992 h1088 h1184 h1408 h1472 h1504 h1728 h1824

theorem h1888 : Frontier rows1888 :=
  merge1888 h0416 h0704 h1088 h1408 h1440 h1728 h1856

theorem h1920 : Frontier rows1920 :=
  merge1920 h0000 h0416 h0704 h0736 h0832 h0864 h0896 h0928 h0960 h1088 h1152 h1184 h1376 h1440 h1472 h1504 h1600 h1632 h1664 h1696 h1728 h1760 h1824 h1856 h1888

theorem h1952 : Frontier rows1952 :=
  merge1952 h1920

theorem h1984 : Frontier rows1984 :=
  merge1984 h1952

theorem h2016 : Frontier rows2016 :=
  merge2016 h1984

theorem h2048 : Frontier rows2048 :=
  merge2048 h2016

theorem h2080 : Frontier rows2080 :=
  merge2080 h2016 h2048

theorem h2112 : Frontier rows2112 :=
  merge2112 h2080

theorem h2144 : Frontier rows2144 :=
  merge2144 h2016 h2080 h2112

theorem h2176 : Frontier rows2176 :=
  merge2176 h2016 h2080 h2112 h2144

theorem h2208 : Frontier rows2208 :=
  merge2208 h2176

theorem h2240 : Frontier rows2240 :=
  merge2240 h0960 h1696 h1984 h2176 h2208

theorem h2272 : Frontier rows2272 :=
  merge2272 h2240

theorem h2304 : Frontier rows2304 :=
  merge2304 h2272

theorem h2336 : Frontier rows2336 :=
  merge2336 h0000 h0960 h1664 h1696 h1920 h2240 h2272 h2304

theorem h2368 : Frontier rows2368 :=
  merge2368 h0736 h1408 h1440 h1888 h2336

theorem h2400 : Frontier rows2400 :=
  merge2400 h2368

theorem h2432 : Frontier rows2432 :=
  merge2432 h2368 h2400

theorem h2464 : Frontier rows2464 :=
  merge2464 h2336 h2368 h2432

theorem h2496 : Frontier rows2496 :=
  merge2496 h2464

theorem h2528 : Frontier rows2528 :=
  merge2528 h2496

theorem h2560 : Frontier rows2560 :=
  merge2560 h2496 h2528

theorem h2592 : Frontier rows2592 :=
  merge2592 h0000 h0736 h0832 h1408 h1440 h1600 h1888 h1920 h2336 h2368 h2464 h2560

theorem root : Proved ⟨9,[]⟩ := fetch h2592 19 rfl

end Eight.Table
