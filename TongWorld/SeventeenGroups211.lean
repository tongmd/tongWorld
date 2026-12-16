import TongWorld.SeventeenFactors211
import TongWorld.PackedGroups

/-! # Grouped rectangles for the 2-pivot test at minor size 22 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 100000000

namespace TongWorld.ArithmeticCuts.TriCut.Seventeen.Q211
open Quick Quick.Grouped

private def g0_0 : Batch labels := (0,[(1,a0,a1),(2,a1,a0),(49,a0,a1),(50,a1,a0),
  (145,a0,a2),(146,a2,a0),(25,a0,a2),(26,a2,a0),
  (73,a0,a4),(74,a4,a0),(169,a0,a4),(170,a4,a0),
  (13,a0,a8),(14,a8,a0),(61,a0,a8),(62,a8,a0),
  (157,a0,a16),(158,a16,a0),(37,a0,a16),(38,a16,a0),
  (85,a0,a32),(86,a32,a0),(181,a0,a32),(182,a32,a0),
  (7,a0,a64),(8,a64,a0),(55,a0,a64),(56,a64,a0),
  (152,a128,a1024),(31,a1024,a128),(80,a128,a2048),(175,a2048,a128),
  (20,a128,a4096),(67,a4096,a128),(164,a128,a8192),(43,a8192,a128),
  (92,a128,a16384),(187,a16384,a128),(5,a128,a32768),(52,a32768,a128),
  (148,a65536,a128),(29,a128,a65536),(15,a512,a768),(63,a768,a512),
  (159,a128,a384),(39,a384,a128),(87,a256,a8448),(183,a8448,a256),
  (9,a256,a1280),(57,a1280,a256),(153,a256,a33024),(33,a33024,a256),
  (81,a256,a4352),(177,a4352,a256),(21,a256,a2304),(69,a2304,a256),
  (165,a256,a16640),(45,a16640,a256),(93,a128,a640),(189,a640,a128)])
private def g1_0 : Batch labels := (1,[(0,a0,a0),(48,a0,a0)])
private def g2_0 : Batch labels := (2,[(144,a0,a0),(24,a0,a0)])
private def g4_0 : Batch labels := (4,[(72,a0,a0),(168,a0,a0)])
private def g8_0 : Batch labels := (8,[(12,a0,a0),(60,a0,a0)])
private def g16_0 : Batch labels := (16,[(156,a0,a0),(36,a0,a0)])
private def g32_0 : Batch labels := (32,[(84,a0,a0),(180,a0,a0)])
private def g64_0 : Batch labels := (64,[(6,a0,a0),(54,a0,a0)])
private def g128_0 : Batch labels := (128,[(150,a1024,a0),(30,a0,a1024),(78,a2048,a0),(174,a0,a2048),
  (18,a4096,a0),(66,a0,a4096),(162,a8192,a0),(42,a0,a8192),
  (90,a16384,a0),(186,a0,a16384),(3,a32768,a0),(51,a0,a32768),
  (147,a0,a65536),(27,a65536,a0),(160,a384,a0),(41,a0,a384),
  (94,a640,a0),(191,a0,a640)])
private def g256_0 : Batch labels := (256,[(75,a65536,a65792),(171,a65792,a65536),(88,a8448,a0),(185,a0,a8448),
  (10,a1280,a0),(59,a0,a1280),(154,a33024,a0),(35,a0,a33024),
  (82,a4352,a0),(179,a0,a4352),(22,a2304,a0),(71,a0,a2304),
  (166,a16640,a0),(47,a0,a16640)])
private def g384_0 : Batch labels := (384,[(161,a0,a128),(40,a128,a0)])
private def g512_0 : Batch labels := (512,[(16,a768,a0),(65,a0,a768)])
private def g640_0 : Batch labels := (640,[(95,a0,a128),(190,a128,a0)])
private def g768_0 : Batch labels := (768,[(17,a0,a512),(64,a512,a0)])
private def g1024_0 : Batch labels := (1024,[(151,a0,a128),(32,a128,a0)])
private def g1280_0 : Batch labels := (1280,[(11,a0,a256),(58,a256,a0)])
private def g2048_0 : Batch labels := (2048,[(79,a0,a128),(176,a128,a0)])
private def g2304_0 : Batch labels := (2304,[(23,a0,a256),(70,a256,a0)])
private def g4096_0 : Batch labels := (4096,[(19,a0,a128),(68,a128,a0)])
private def g4352_0 : Batch labels := (4352,[(83,a0,a256),(178,a256,a0)])
private def g8192_0 : Batch labels := (8192,[(163,a0,a128),(44,a128,a0)])
private def g8448_0 : Batch labels := (8448,[(89,a0,a256),(184,a256,a0)])
private def g16384_0 : Batch labels := (16384,[(91,a0,a128),(188,a128,a0)])
private def g16640_0 : Batch labels := (16640,[(167,a0,a256),(46,a256,a0)])
private def g32768_0 : Batch labels := (32768,[(4,a0,a128),(53,a128,a0)])
private def g33024_0 : Batch labels := (33024,[(155,a0,a256),(34,a256,a0)])
private def g65536_0 : Batch labels := (65536,[(149,a128,a0),(28,a0,a128),(76,a65792,a256),(173,a256,a65792)])
private def g65792_0 : Batch labels := (65792,[(77,a256,a65536),(172,a65536,a256)])
def batches : List (Batch labels) := [g0_0,g1_0,g2_0,g4_0,g8_0,g16_0,g32_0,g64_0,g128_0,g256_0,
  g384_0,g512_0,g640_0,g768_0,g1024_0,g1280_0,g2048_0,g2304_0,g4096_0,g4352_0,
  g8192_0,g8448_0,g16384_0,g16640_0,g32768_0,g33024_0,g65536_0,g65792_0]

end TongWorld.ArithmeticCuts.TriCut.Seventeen.Q211
