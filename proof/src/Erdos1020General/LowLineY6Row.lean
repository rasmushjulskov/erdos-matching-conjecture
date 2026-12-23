import Erdos1020General.LowLineSlots
import Erdos1020General.LowLineY6

/-! The open queue entries of the low region at the matching parameter 6, with their original
slots and digests. Written by `notes/chord/smooth/slots.py`. -/

namespace Erdos1020.LowLine.Y6
open Stamp Dyad Erdos1020.Domains Slice.Traces.Moments

theorem line : Row 6 := ⟨by norm_num,by norm_num,fun _ h => certificate h⟩

/-- Slot, piece and digest. Lean does not interpret slots and digests here. -/
def pieces : List (ℕ × Spot × ℕ) := [
  (311, .fixed 6 5, 0x79df4bdf168be756ebc545222f64a180b12ca2f7e8bd0987a279f29c1409c5f8),
  (312, .fixed 6 6, 0x1525050928f3f8dd0ebf781046906daa4cc81bf3e073a2ef5f049e3616f729ec),
  (313, .fixed 6 7, 0xb16ea48c74e7f4dd982b9d8d6f966aa4638ccfc064743c5f1c22f3394a70f932),
  (314, .fixed 6 8, 0xcad0f9065fc401467ef00cce3fb18aa7870417c58d9f9ecf63ebb0ad0ecb7d8d),
  (315, .fixed 6 9, 0x627a38719c537a2080325b7ca9ee5a4ad49baa7b0d87b66147450d50250f692f),
  (316, .fixed 6 10, 0xcca987d983321f464213d7365f57262119de53bb805400a5b72548dd9aa81bf1),
  (317, .fixed 6 11, 0x4d772b1fab476536eef74d75f553f0b7c504e86f4eb73934959dba8b5f331f5c),
  (318, .fixed 6 12, 0x578bbc2ac2bad6e348fead677d45b91d410a885822b24210a0b943c568319be5),
  (319, .fixed 6 13, 0x99438f5cfca6dbd1fb362b1e462e096214ab7b8b38c2b051f0ed49cab15c42a4),
  (320, .fixed 6 14, 0x567ef00bbac0a253fb33258abcfa65301a620417feb432d4a80330392dfa2d05),
  (321, .fixed 6 15, 0x448d8a3ec9286c407723bce7c34ed326a4be361e0d256a97eea7e571f996c616),
  (322, .fixed 6 16, 0x4dec80ad79821ff890c10740ef09b64f71cf82090e1b3a5d57c5548f918108aa),
  (323, .fixed 6 17, 0xeb2399902ea65afba9ff0e9b888256f7b6455a26198d240c3c0c1fe2eeac44f8),
  (324, .fixed 6 18, 0x60dd0c4ea28505fcd93886cb852c14c1f0723b6a93cfa266179e2261c40cfa96),
  (325, .fixed 6 19, 0x5beabb59f4465732da2addf08027ee6c3e3893f433bb5186020ee4077b1d2c16),
  (326, .fixed 6 20, 0xb1524e7849e45b6bb1aa13b491bcd2ed703e42bdcfcc324ce912aa700cb54789),
  (327, .fixed 6 21, 0xe7d91857efc31cbfb6a56c420dae86a450f003a60641e2bebca33a5552a906d1),
  (328, .fixed 6 22, 0xb0440a3ba97120e7292c5faec30d4fde4143b027dedff9e1bd7ac5eae0048f30),
  (329, .fixed 6 23, 0x22dc95331412047875e46b4e8f798254063c1a162db6f933b9ca72ff564d9e86),
  (3882, .vertical 6 ⟨1,48,1,24⟩, 0x2c0f6c27b6d321b15e018c3a6871292d52a9bdd371533ba4d5588c3c47c92793),
  (3883, .vertical 6 ⟨1,98,1,49⟩, 0xa2685f16e6420d3bc9c093a59a3eb9e26982084f41ee468937c37f79076af9c5),
  (3884, .vertical 6 ⟨1,131,1,99⟩, 0x4a07f5ba965bfd562742ab0e2511e3b865e2ba80795aed98768d46b105c18076),
  (3885, .vertical 6 ⟨1,396,1,132⟩, 0x5a992d08e22ac5c9cfbf341ac573f78e01002d4d2ad16f97d39b69bc885f1d00),
  (3886, .vertical 6 ⟨0,1,1,397⟩, 0x67ae83615a3256788fdb85aaaa9409fd3a22d313b32c73438cce55632ec86ebd)]

theorem pieces_done : ∀ q ∈ pieces, Pocket.Done .low q.2.1 := by
  have h : (pieces.all fun q => Row.holds 6 q.2.1) = true := by decide +kernel
  exact fun q m => line.done (List.all_eq_true.mp h q m)

#print axioms line
#print axioms pieces_done
end Erdos1020.LowLine.Y6
