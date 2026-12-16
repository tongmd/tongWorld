import TongWorld.WeightChain

/-! # Two weighted contractions at order nineteen

The three lists give the coordinate weights in ascending order of
the coordinate. Each word encodes 30 diagonal positions, most
significant first. Each of the four fields of a position has five bits.
-/

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen

set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 20000000
set_option maxRecDepth 9000

private def arms (u : ℕ) : Arm 19 30 := fun i =>
  let f (k : ℕ) := (u >>> (5*(4*(29-i.val)+k))) % 32
  ((Fin.ofNat' _ (f 3),Fin.ofNat' _ (f 2)),(Fin.ofNat' _ (f 1),Fin.ofNat' _ (f 0)))

namespace Case1

private def a : Fin 19 → ℕ :=
  ![640,575,574,573,572,571,570,569,504,503,438,501,500,499,498,497,496,367,302]
private def b : Fin 19 → ℕ :=
  ![576,575,510,509,508,507,506,505,440,503,374,501,500,499,498,497,496,303,238]
private def c : Fin 19 → ℕ :=
  ![576,511,510,509,508,507,506,505,440,503,374,501,500,499,498,497,304,495,238]
private def word : ℕ :=
  0x43000c450104401443044200841009c0a0984a0c8401080610c05110041140311c01144210002a0184201c410c400118020a0080885008052100321202800846020220a8071282602827

theorem weighted_1 {K : Type*} [Field K] {A B : Table 19 K} (h : Splits A B)
    (hu : Uses (394496,394496,328960) (orders A) (orders (turn A)) (orders (turn (turn A)))) :
    PolyDetected 15 B := by
  have hd : DropOK (394496,394496,328960) a b c 1454 := by
    unfold DropOK
    decide +kernel
  have ht : InitialChain (r:=15) a b c 1454 ![4101,262,263232] (arms word) := by
    unfold InitialChain
    decide +kernel
  exact weight_detect h hu hd (detected_initial_chain (by decide) ht)

end Case1

namespace Case2

private def a : Fin 19 → ℕ :=
  ![576,511,510,509,508,507,506,505,440,503,374,501,500,499,498,497,496,303,238]
private def b : Fin 19 → ℕ :=
  ![640,575,574,573,572,571,570,569,504,503,438,501,500,499,498,497,496,367,302]
private def c : Fin 19 → ℕ :=
  ![576,511,510,509,508,507,506,505,440,503,374,501,500,499,498,497,496,303,238]
private def word : ℕ :=
  0x4310082800c2a01c4a020220482009044094430984209c410a4010c800100110844702823104271082610c251102412408088460a80300032024210444011c0a0801208c450a00212807

theorem weighted_2 {K : Type*} [Field K] {A B : Table 19 K} (h : Splits A B)
    (hu : Uses (394496,394496,394496) (orders A) (orders (turn A)) (orders (turn (turn A)))) :
    PolyDetected 15 B := by
  have hd : DropOK (394496,394496,394496) a b c 1454 := by
    unfold DropOK
    decide +kernel
  have ht : InitialChain (r:=15) a b c 1454 ![33920,289,49154] (arms word) := by
    unfold InitialChain
    decide +kernel
  exact weight_detect h hu hd (detected_initial_chain (by decide) ht)

end Case2

end TongWorld.ArithmeticCuts.TriCut.Nineteen
