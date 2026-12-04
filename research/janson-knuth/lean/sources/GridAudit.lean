import GridPart00
import GridPart01
import GridPart02
import GridPart03
import GridPart04
import GridPart05
import GridPart06
import GridPart07
import GridPart08
import GridPart09
import GridPart10
import GridPart11
import GridPart12

namespace Shellsort.JK.GridEvidence
open Shellsort.JK.Abel
set_option maxRecDepth 250000
set_option maxHeartbeats 0

def catalogue : List GridCover := [curve000,curve001,curve002,curve003,curve004,curve005,curve006,curve007,curve008,curve009,curve010,curve011,curve012,curve013,curve014,curve015,curve016,curve017,curve018,curve019,curve020,curve021,curve022,curve023,curve024,curve025,curve026,curve027,curve028,curve029,curve030,curve031,curve032,curve033,curve034,curve035,curve036,curve037,curve038,curve039,curve040,curve041,curve042,curve043,curve044,curve045,curve046,curve047,curve048,curve049,curve050,curve051,curve052,curve053,curve054,curve055,curve056,curve057,curve058,curve059,curve060,curve061,curve062,curve063,curve064,curve065,curve066,curve067,curve068,curve069,curve070,curve071,curve072,curve073,curve074,curve075,curve076,curve077,curve078,curve079,curve080,curve081,curve082,curve083,curve084,curve085,curve086,curve087,curve088,curve089,curve090,curve091,curve092,curve093,curve094,curve095,curve096,curve097,curve098,curve099,curve100,curve101,curve102,curve103,curve104,curve105,curve106,curve107,curve108,curve109,curve110,curve111,curve112,curve113,curve114,curve115,curve116,curve117,curve118,curve119,curve120,curve121,curve122,curve123,curve124,curve125,curve126,curve127,curve128,curve129,curve130,curve131,curve132,curve133,curve134,curve135,curve136,curve137,curve138,curve139,curve140,curve141,curve142,curve143,curve144,curve145,curve146,curve147,curve148,curve149,curve150,curve151,curve152,curve153,curve154]
theorem catalogue_passes : catalogue.all (fun c => c.passes (2^32)) = true := by
  simp only [catalogue, List.all_cons, List.all_nil, Bool.true_and, curve000_passes,curve001_passes,curve002_passes,curve003_passes,curve004_passes,curve005_passes,curve006_passes,curve007_passes,curve008_passes,curve009_passes,curve010_passes,curve011_passes,curve012_passes,curve013_passes,curve014_passes,curve015_passes,curve016_passes,curve017_passes,curve018_passes,curve019_passes,curve020_passes,curve021_passes,curve022_passes,curve023_passes,curve024_passes,curve025_passes,curve026_passes,curve027_passes,curve028_passes,curve029_passes,curve030_passes,curve031_passes,curve032_passes,curve033_passes,curve034_passes,curve035_passes,curve036_passes,curve037_passes,curve038_passes,curve039_passes,curve040_passes,curve041_passes,curve042_passes,curve043_passes,curve044_passes,curve045_passes,curve046_passes,curve047_passes,curve048_passes,curve049_passes,curve050_passes,curve051_passes,curve052_passes,curve053_passes,curve054_passes,curve055_passes,curve056_passes,curve057_passes,curve058_passes,curve059_passes,curve060_passes,curve061_passes,curve062_passes,curve063_passes,curve064_passes,curve065_passes,curve066_passes,curve067_passes,curve068_passes,curve069_passes,curve070_passes,curve071_passes,curve072_passes,curve073_passes,curve074_passes,curve075_passes,curve076_passes,curve077_passes,curve078_passes,curve079_passes,curve080_passes,curve081_passes,curve082_passes,curve083_passes,curve084_passes,curve085_passes,curve086_passes,curve087_passes,curve088_passes,curve089_passes,curve090_passes,curve091_passes,curve092_passes,curve093_passes,curve094_passes,curve095_passes,curve096_passes,curve097_passes,curve098_passes,curve099_passes,curve100_passes,curve101_passes,curve102_passes,curve103_passes,curve104_passes,curve105_passes,curve106_passes,curve107_passes,curve108_passes,curve109_passes,curve110_passes,curve111_passes,curve112_passes,curve113_passes,curve114_passes,curve115_passes,curve116_passes,curve117_passes,curve118_passes,curve119_passes,curve120_passes,curve121_passes,curve122_passes,curve123_passes,curve124_passes,curve125_passes,curve126_passes,curve127_passes,curve128_passes,curve129_passes,curve130_passes,curve131_passes,curve132_passes,curve133_passes,curve134_passes,curve135_passes,curve136_passes,curve137_passes,curve138_passes,curve139_passes,curve140_passes,curve141_passes,curve142_passes,curve143_passes,curve144_passes,curve145_passes,curve146_passes,curve147_passes,curve148_passes,curve149_passes,curve150_passes,curve151_passes,curve152_passes,curve153_passes,curve154_passes]

def assignments : List ((ℕ × ℕ) × List GridCover) :=
  [((11,25),[curve000,curve001,curve002,curve010,curve031,curve058,curve082,curve102,curve120,curve137]),
  ((11,26),[curve000,curve001,curve002,curve010,curve031,curve058,curve082,curve102,curve120,curve137]),
  ((11,27),[curve000,curve001,curve002,curve010,curve031,curve058,curve082,curve102,curve120,curve137]),
  ((11,28),[curve000,curve001,curve002,curve010,curve031,curve058,curve082,curve102,curve120,curve137]),
  ((11,29),[curve000,curve001,curve002,curve010,curve031,curve058,curve082,curve102,curve120,curve137]),
  ((11,30),[curve000,curve001,curve002,curve011,curve032,curve059,curve083,curve103,curve121,curve138]),
  ((11,31),[curve000,curve001,curve002,curve011,curve032,curve059,curve083,curve103,curve121,curve138]),
  ((11,32),[curve000,curve001,curve002,curve012,curve033,curve060,curve084,curve104,curve122,curve139]),
  ((11,34),[curve000,curve001,curve002,curve013,curve034,curve061,curve085,curve105,curve122,curve140]),
  ((11,35),[curve000,curve001,curve002,curve013,curve034,curve061,curve085,curve105,curve122,curve140]),
  ((11,36),[curve000,curve001,curve002,curve014,curve035,curve062,curve086,curve106,curve123,curve141]),
  ((11,37),[curve000,curve001,curve002,curve014,curve035,curve062,curve086,curve106,curve123,curve141]),
  ((11,38),[curve000,curve001,curve002,curve014,curve035,curve062,curve086,curve106,curve123,curve141]),
  ((11,39),[curve000,curve001,curve002,curve014,curve035,curve062,curve086,curve106,curve123,curve141]),
  ((11,40),[curve000,curve001,curve002,curve014,curve035,curve062,curve086,curve106,curve123,curve141]),
  ((11,41),[curve000,curve001,curve002,curve014,curve036,curve063,curve086,curve106,curve123,curve141]),
  ((11,42),[curve000,curve001,curve002,curve014,curve036,curve063,curve086,curve106,curve123,curve141]),
  ((11,43),[curve000,curve001,curve002,curve014,curve037,curve064,curve086,curve106,curve123,curve141]),
  ((11,45),[curve000,curve001,curve002,curve014,curve037,curve064,curve086,curve106,curve123,curve141]),
  ((11,46),[curve000,curve001,curve002,curve014,curve037,curve064,curve086,curve106,curve123,curve141]),
  ((11,47),[curve000,curve001,curve002,curve015,curve038,curve065,curve087,curve107,curve124,curve142]),
  ((11,48),[curve000,curve001,curve002,curve015,curve038,curve065,curve087,curve107,curve124,curve142]),
  ((11,49),[curve000,curve001,curve002,curve015,curve038,curve065,curve087,curve107,curve124,curve142]),
  ((11,50),[curve000,curve001,curve002,curve015,curve038,curve065,curve087,curve107,curve124,curve142]),
  ((11,51),[curve000,curve001,curve002,curve015,curve038,curve065,curve087,curve107,curve124,curve142]),
  ((11,52),[curve000,curve001,curve002,curve015,curve038,curve065,curve087,curve107,curve124,curve142]),
  ((11,53),[curve000,curve001,curve002,curve015,curve038,curve065,curve087,curve107,curve124,curve142]),
  ((11,54),[curve000,curve001,curve002,curve015,curve038,curve065,curve087,curve107,curve124,curve142]),
  ((11,57),[curve000,curve001,curve002,curve015,curve038,curve065,curve087,curve107,curve124,curve142]),
  ((11,58),[curve000,curve001,curve002,curve015,curve038,curve065,curve087,curve107,curve124,curve142]),
  ((11,59),[curve000,curve001,curve002,curve015,curve038,curve065,curve087,curve107,curve124,curve142]),
  ((11,60),[curve000,curve001,curve002,curve015,curve038,curve065,curve087,curve107,curve124,curve142]),
  ((11,61),[curve000,curve001,curve002,curve015,curve038,curve065,curve087,curve107,curve124,curve142]),
  ((11,62),[curve000,curve001,curve002,curve015,curve038,curve065,curve087,curve107,curve124,curve142]),
  ((11,63),[curve000,curve001,curve002,curve015,curve038,curve065,curve087,curve107,curve124,curve142]),
  ((11,64),[curve000,curve001,curve002,curve015,curve038,curve065,curve087,curve107,curve124,curve142]),
  ((11,65),[curve000,curve001,curve002,curve015,curve038,curve065,curve087,curve107,curve124,curve142]),
  ((11,71),[curve000,curve001,curve002,curve015,curve038,curve065,curve087,curve107,curve124,curve142]),
  ((11,73),[curve000,curve001,curve002,curve015,curve038,curve065,curve087,curve107,curve124,curve142]),
  ((11,74),[curve000,curve001,curve002,curve015,curve038,curve065,curve087,curve107,curve124,curve142]),
  ((11,75),[curve000,curve001,curve002,curve015,curve038,curve065,curve087,curve107,curve124,curve142]),
  ((11,76),[curve000,curve001,curve003,curve016,curve039,curve066,curve088,curve108,curve125,curve143]),
  ((11,82),[curve000,curve001,curve003,curve016,curve039,curve066,curve088,curve108,curve125,curve143]),
  ((11,84),[curve000,curve001,curve003,curve016,curve039,curve066,curve088,curve108,curve125,curve143]),
  ((11,85),[curve000,curve001,curve003,curve016,curve039,curve066,curve088,curve108,curve125,curve143]),
  ((11,86),[curve000,curve001,curve003,curve016,curve039,curve066,curve088,curve108,curve125,curve143]),
  ((11,87),[curve000,curve001,curve003,curve016,curve039,curve066,curve088,curve108,curve125,curve143]),
  ((11,98),[curve000,curve001,curve003,curve016,curve039,curve066,curve088,curve108,curve125,curve143]),
  ((11,109),[curve000,curve001,curve003,curve016,curve039,curve066,curve088,curve108,curve125,curve143]),
  ((11,120),[curve000,curve001,curve003,curve016,curve039,curve066,curve088,curve108,curve125,curve143]),
  ((11,131),[curve000,curve001,curve003,curve016,curve039,curve066,curve088,curve108,curve125,curve143]),
  ((12,25),[curve000,curve001,curve004,curve017,curve040,curve067,curve089,curve109,curve126,curve144]),
  ((12,29),[curve000,curve001,curve004,curve018,curve041,curve068,curve089,curve109,curve126,curve144]),
  ((12,31),[curve000,curve001,curve004,curve019,curve042,curve069,curve090,curve109,curve126,curve144]),
  ((12,35),[curve000,curve001,curve004,curve020,curve043,curve070,curve091,curve109,curve126,curve144]),
  ((12,37),[curve000,curve001,curve004,curve020,curve044,curve071,curve091,curve109,curve126,curve144]),
  ((12,41),[curve000,curve001,curve005,curve021,curve045,curve072,curve092,curve110,curve127,curve145]),
  ((12,43),[curve000,curve001,curve005,curve021,curve045,curve072,curve092,curve110,curve127,curve145]),
  ((12,47),[curve000,curve001,curve005,curve021,curve045,curve072,curve092,curve110,curve127,curve145]),
  ((12,59),[curve000,curve001,curve005,curve022,curve046,curve073,curve093,curve111,curve128,curve146]),
  ((12,71),[curve000,curve001,curve005,curve023,curve047,curve074,curve094,curve112,curve129,curve147]),
  ((13,25),[curve000,curve001,curve005,curve024,curve048,curve075,curve095,curve113,curve130,curve148]),
  ((13,27),[curve000,curve001,curve006,curve025,curve049,curve076,curve096,curve114,curve131,curve149]),
  ((13,28),[curve000,curve001,curve006,curve025,curve049,curve076,curve096,curve114,curve131,curve149]),
  ((13,29),[curve000,curve001,curve006,curve025,curve049,curve076,curve096,curve114,curve131,curve149]),
  ((13,30),[curve000,curve001,curve006,curve025,curve049,curve076,curve096,curve114,curve131,curve149]),
  ((13,31),[curve000,curve001,curve006,curve025,curve049,curve076,curve096,curve114,curve131,curve149]),
  ((13,32),[curve000,curve001,curve006,curve025,curve049,curve076,curve096,curve114,curve131,curve149]),
  ((13,33),[curve000,curve001,curve006,curve025,curve049,curve076,curve096,curve114,curve131,curve149]),
  ((13,34),[curve000,curve001,curve006,curve025,curve049,curve076,curve096,curve114,curve131,curve149]),
  ((13,35),[curve000,curve001,curve006,curve025,curve049,curve076,curve096,curve114,curve131,curve149]),
  ((13,36),[curve000,curve001,curve006,curve025,curve049,curve076,curve096,curve114,curve131,curve149]),
  ((13,37),[curve000,curve001,curve007,curve026,curve050,curve077,curve097,curve115,curve132,curve150]),
  ((13,38),[curve000,curve001,curve007,curve026,curve050,curve077,curve097,curve115,curve132,curve150]),
  ((13,51),[curve000,curve001,curve008,curve027,curve051,curve078,curve098,curve116,curve133,curve151]),
  ((14,25),[curve000,curve001,curve008,curve028,curve052,curve079,curve099,curve117,curve134,curve152]),
  ((14,27),[curve000,curve001,curve008,curve029,curve053,curve080,curve100,curve118,curve135,curve153]),
  ((14,29),[curve000,curve001,curve009,curve030,curve054,curve081,curve101,curve119,curve136,curve154]),
  ((14,41),[curve000,curve001,curve009,curve030,curve054,curve081,curve101,curve119,curve136,curve154]),
  ((15,26),[curve000,curve001,curve009,curve030,curve054,curve081,curve101,curve119,curve136,curve154]),
  ((15,28),[curve000,curve001,curve009,curve030,curve055,curve081,curve101,curve119,curve136,curve154]),
  ((15,29),[curve000,curve001,curve009,curve030,curve056,curve081,curve101,curve119,curve136,curve154]),
  ((16,31),[curve000,curve001,curve009,curve030,curve057,curve081,curve101,curve119,curve136,curve154])]

theorem assignments_check : assignments.all (fun entry =>
    GridCover.joins 8192 0 entry.2) = true := by decide +kernel

theorem assigned_passes : assignments.all (fun entry =>
    entry.2.all (fun c => c.passes (2^32))) = true := by
  simp only [assignments, List.all_cons, List.all_nil, Bool.true_and, curve000_passes,curve001_passes,curve002_passes,curve003_passes,curve004_passes,curve005_passes,curve006_passes,curve007_passes,curve008_passes,curve009_passes,curve010_passes,curve011_passes,curve012_passes,curve013_passes,curve014_passes,curve015_passes,curve016_passes,curve017_passes,curve018_passes,curve019_passes,curve020_passes,curve021_passes,curve022_passes,curve023_passes,curve024_passes,curve025_passes,curve026_passes,curve027_passes,curve028_passes,curve029_passes,curve030_passes,curve031_passes,curve032_passes,curve033_passes,curve034_passes,curve035_passes,curve036_passes,curve037_passes,curve038_passes,curve039_passes,curve040_passes,curve041_passes,curve042_passes,curve043_passes,curve044_passes,curve045_passes,curve046_passes,curve047_passes,curve048_passes,curve049_passes,curve050_passes,curve051_passes,curve052_passes,curve053_passes,curve054_passes,curve055_passes,curve056_passes,curve057_passes,curve058_passes,curve059_passes,curve060_passes,curve061_passes,curve062_passes,curve063_passes,curve064_passes,curve065_passes,curve066_passes,curve067_passes,curve068_passes,curve069_passes,curve070_passes,curve071_passes,curve072_passes,curve073_passes,curve074_passes,curve075_passes,curve076_passes,curve077_passes,curve078_passes,curve079_passes,curve080_passes,curve081_passes,curve082_passes,curve083_passes,curve084_passes,curve085_passes,curve086_passes,curve087_passes,curve088_passes,curve089_passes,curve090_passes,curve091_passes,curve092_passes,curve093_passes,curve094_passes,curve095_passes,curve096_passes,curve097_passes,curve098_passes,curve099_passes,curve100_passes,curve101_passes,curve102_passes,curve103_passes,curve104_passes,curve105_passes,curve106_passes,curve107_passes,curve108_passes,curve109_passes,curve110_passes,curve111_passes,curve112_passes,curve113_passes,curve114_passes,curve115_passes,curve116_passes,curve117_passes,curve118_passes,curve119_passes,curve120_passes,curve121_passes,curve122_passes,curve123_passes,curve124_passes,curve125_passes,curve126_passes,curve127_passes,curve128_passes,curve129_passes,curve130_passes,curve131_passes,curve132_passes,curve133_passes,curve134_passes,curve135_passes,curve136_passes,curve137_passes,curve138_passes,curve139_passes,curve140_passes,curve141_passes,curve142_passes,curve143_passes,curve144_passes,curve145_passes,curve146_passes,curve147_passes,curve148_passes,curve149_passes,curve150_passes,curve151_passes,curve152_passes,curve153_passes,curve154_passes]

end Shellsort.JK.GridEvidence
