import TongWorld.NineteenFactors212
import TongWorld.PackedGroups

/-! # Grouped rectangles for the 2-pivot test at minor size 24 -/

set_option Elab.async false
set_option maxRecDepth 60000
set_option maxHeartbeats 180000000

namespace TongWorld.ArithmeticCuts.TriCut.Nineteen.Q212
open Quick Quick.Grouped

private def g0_0 : Batch labels := (0,[(1,a0,a1),(2,a1,a0),(49,a0,a1),(50,a1,a0),
  (145,a0,a2),(146,a2,a0),(25,a0,a2),(26,a2,a0),
  (73,a0,a4),(74,a4,a0),(169,a0,a4),(170,a4,a0),
  (13,a0,a8),(14,a8,a0),(61,a0,a8),(62,a8,a0),
  (157,a0,a16),(158,a16,a0),(37,a0,a16),(38,a16,a0),
  (133,a0,a32),(134,a32,a0),(85,a0,a32),(86,a32,a0),
  (181,a0,a64),(182,a64,a0),(7,a0,a64),(8,a64,a0),
  (55,a0,a128),(56,a128,a0),(151,a0,a128),(152,a128,a0),
  (32,a256,a65536),(127,a65536,a256),(80,a256,a8192),(175,a8192,a256),
  (20,a256,a2048),(67,a2048,a256),(164,a256,a131072),(43,a131072,a256),
  (140,a256,a16384),(91,a16384,a256),(188,a256,a4096),(4,a4096,a256),
  (53,a256,a32768),(148,a32768,a256),(27,a512,a4608),(75,a4608,a512),
  (171,a256,a262144),(15,a262144,a256),(63,a512,a33280),(159,a33280,a512),
  (39,a1024,a1536),(135,a1536,a1024),(87,a512,a131584),(183,a131584,a512),
  (9,a512,a8704),(57,a8704,a512),(153,a512,a2560),(33,a2560,a512),
  (129,a512,a66048),(81,a66048,a512),(177,a256,a768),(21,a768,a256),
  (69,a512,a16896),(165,a16896,a512),(45,a256,a1280),(141,a1280,a256)])
private def g1_0 : Batch labels := (1,[(0,a0,a0),(48,a0,a0)])
private def g2_0 : Batch labels := (2,[(144,a0,a0),(24,a0,a0)])
private def g4_0 : Batch labels := (4,[(72,a0,a0),(168,a0,a0)])
private def g8_0 : Batch labels := (8,[(12,a0,a0),(60,a0,a0)])
private def g16_0 : Batch labels := (16,[(156,a0,a0),(36,a0,a0)])
private def g32_0 : Batch labels := (32,[(132,a0,a0),(84,a0,a0)])
private def g64_0 : Batch labels := (64,[(180,a0,a0),(6,a0,a0)])
private def g128_0 : Batch labels := (128,[(54,a0,a0),(150,a0,a0)])
private def g256_0 : Batch labels := (256,[(30,a65536,a0),(126,a0,a65536),(78,a8192,a0),(174,a0,a8192),
  (18,a2048,a0),(66,a0,a2048),(162,a131072,a0),(42,a0,a131072),
  (138,a16384,a0),(90,a0,a16384),(186,a4096,a0),(3,a0,a4096),
  (51,a32768,a0),(147,a0,a32768),(172,a262144,a0),(17,a0,a262144),
  (178,a768,a0),(23,a0,a768),(46,a1280,a0),(143,a0,a1280)])
private def g512_0 : Batch labels := (512,[(28,a4608,a0),(77,a0,a4608),(64,a33280,a0),(161,a0,a33280),
  (88,a131584,a0),(185,a0,a131584),(10,a8704,a0),(59,a0,a8704),
  (154,a2560,a0),(35,a0,a2560),(130,a66048,a0),(83,a0,a66048),
  (70,a16896,a0),(167,a0,a16896),(93,a262144,a262656),(189,a262656,a262144)])
private def g768_0 : Batch labels := (768,[(179,a0,a256),(22,a256,a0)])
private def g1024_0 : Batch labels := (1024,[(40,a1536,a0),(137,a0,a1536)])
private def g1280_0 : Batch labels := (1280,[(47,a0,a256),(142,a256,a0)])
private def g1536_0 : Batch labels := (1536,[(41,a0,a1024),(136,a1024,a0)])
private def g2048_0 : Batch labels := (2048,[(19,a0,a256),(68,a256,a0)])
private def g2560_0 : Batch labels := (2560,[(155,a0,a512),(34,a512,a0)])
private def g4096_0 : Batch labels := (4096,[(187,a0,a256),(5,a256,a0)])
private def g4608_0 : Batch labels := (4608,[(29,a0,a512),(76,a512,a0)])
private def g8192_0 : Batch labels := (8192,[(79,a0,a256),(176,a256,a0)])
private def g8704_0 : Batch labels := (8704,[(11,a0,a512),(58,a512,a0)])
private def g16384_0 : Batch labels := (16384,[(139,a0,a256),(92,a256,a0)])
private def g16896_0 : Batch labels := (16896,[(71,a0,a512),(166,a512,a0)])
private def g32768_0 : Batch labels := (32768,[(52,a0,a256),(149,a256,a0)])
private def g33280_0 : Batch labels := (33280,[(65,a0,a512),(160,a512,a0)])
private def g65536_0 : Batch labels := (65536,[(31,a0,a256),(128,a256,a0)])
private def g66048_0 : Batch labels := (66048,[(131,a0,a512),(82,a512,a0)])
private def g131072_0 : Batch labels := (131072,[(163,a0,a256),(44,a256,a0)])
private def g131584_0 : Batch labels := (131584,[(89,a0,a512),(184,a512,a0)])
private def g262144_0 : Batch labels := (262144,[(173,a0,a256),(16,a256,a0),(94,a262656,a512),(191,a512,a262656)])
private def g262656_0 : Batch labels := (262656,[(95,a512,a262144),(190,a262144,a512)])
def batches : List (Batch labels) := [g0_0,g1_0,g2_0,g4_0,g8_0,g16_0,g32_0,g64_0,g128_0,g256_0,
  g512_0,g768_0,g1024_0,g1280_0,g1536_0,g2048_0,g2560_0,g4096_0,g4608_0,g8192_0,
  g8704_0,g16384_0,g16896_0,g32768_0,g33280_0,g65536_0,g66048_0,g131072_0,g131584_0,g262144_0,
  g262656_0]

end TongWorld.ArithmeticCuts.TriCut.Nineteen.Q212
