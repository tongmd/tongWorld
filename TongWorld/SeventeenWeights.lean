import TongWorld.WeightChain

/-! # Three weighted contractions at order seventeen

The three lists give the coordinate weights in ascending order of
the coordinate. Each word encodes 28 diagonal positions, most
significant first. Each of the four fields of a position has five bits.
-/

namespace TongWorld.ArithmeticCuts.TriCut.Seventeen

set_option synthInstance.maxSize 4000
set_option synthInstance.maxHeartbeats 500000
set_option maxHeartbeats 10000000
set_option maxRecDepth 9000

private def arms (u : ℕ) : Arm 17 28 := fun i =>
  let f (k : ℕ) := (u >>> (5*(4*(27-i.val)+k))) % 32
  ((Fin.ofNat' _ (f 3),Fin.ofNat' _ (f 2)),(Fin.ofNat' _ (f 1),Fin.ofNat' _ (f 0)))

namespace Case1

private def a : Fin 17 → ℕ :=
  ![640,639,638,573,508,507,506,505,440,503,502,501,500,435,434,369,496]
private def b : Fin 17 → ℕ :=
  ![576,511,510,509,508,507,506,505,440,503,502,501,500,307,306,305,496]
private def c : Fin 17 → ℕ :=
  ![576,511,510,509,508,507,506,505,440,503,502,501,500,307,306,305,496]
private def word : ℕ :=
  0x14430184201c4100048034230382203c210804d0b8020bc01114030b440020240a00413420120000042f0082e0880e01028090081002d00c4508c0d0840f104071080610c05

theorem weighted_1 {K : Type*} [Field K] {A B : Table 17 K} (h : Splits A B)
    (hu : Uses (57600,57600,57600) (orders A) (orders (turn A)) (orders (turn (turn A)))) :
    PolyDetected 14 B := by
  have hd : DropOK (57600,57600,57600) a b c 1456 := by
    unfold DropOK
    decide +kernel
  have ht : InitialChain (r:=14) a b c 1456 ![266,17,33536] (arms word) := by
    unfold InitialChain
    decide +kernel
  exact weight_detect h hu hd (detected_initial_chain (by decide) ht)

end Case1

namespace Case2

private def a : Fin 17 → ℕ :=
  ![576,511,510,509,508,507,506,441,504,375,502,501,500,499,370,497,240]
private def b : Fin 17 → ℕ :=
  ![576,511,510,509,508,507,506,441,504,375,502,501,500,499,498,305,240]
private def c : Fin 17 → ℕ :=
  ![640,575,574,573,572,571,570,505,504,439,502,501,500,499,498,369,304]
private def word : ℕ :=
  0x3c200880508c04090030c040024261080711801098091003013c210044600c24010230142201c28018290bc00114020944911c27124250002f0084509c080a4060844f0800f

theorem weighted_2 {K : Type*} [Field K] {A B : Table 17 K} (h : Splits A B)
    (hu : Uses (82560,98944,98944) (orders A) (orders (turn A)) (orders (turn (turn A)))) :
    PolyDetected 14 B := by
  have hd : DropOK (82560,98944,98944) a b c 1456 := by
    unfold DropOK
    decide +kernel
  have ht : InitialChain (r:=14) a b c 1456 ![1029,16898,640] (arms word) := by
    unfold InitialChain
    decide +kernel
  exact weight_detect h hu hd (detected_initial_chain (by decide) ht)

end Case2

namespace Case3

private def a : Fin 17 → ℕ :=
  ![576,575,574,509,508,507,506,505,504,439,502,501,500,499,498,369,304]
private def b : Fin 17 → ℕ :=
  ![576,511,510,509,508,507,506,441,504,439,502,501,500,499,498,369,304]
private def c : Fin 17 → ℕ :=
  ![576,511,510,509,508,507,506,441,504,439,502,501,500,499,498,369,304]
private def word : ℕ :=
  0x184103c21080100840f088090940709049098470bc010c000104061080510c0409c461140211827010430144211c2612424000300042f0082900c440a40301c250402002422

theorem weighted_3 {K : Type*} [Field K] {A B : Table 17 K} (h : Splits A B)
    (hu : Uses (98944,98944,98944) (orders A) (orders (turn A)) (orders (turn (turn A)))) :
    PolyDetected 14 B := by
  have hd : DropOK (98944,98944,98944) a b c 1456 := by
    unfold DropOK
    decide +kernel
  have ht : InitialChain (r:=14) a b c 1456 ![16392,49,769] (arms word) := by
    unfold InitialChain
    decide +kernel
  exact weight_detect h hu hd (detected_initial_chain (by decide) ht)

end Case3

end TongWorld.ArithmeticCuts.TriCut.Seventeen
