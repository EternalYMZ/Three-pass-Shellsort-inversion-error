import PhysicalIntegerBudget
import TailTables

namespace Shellsort.JK.Spectrum
open Shellsort.JK.Tail Shellsort.JK.Tail.Tables
set_option maxRecDepth 100000
set_option maxHeartbeats 0

def iHeatPass (N g : ℕ) (p : Profile) : Bool :=
  decide (0<listPrice p.heights ∧
    (297*1500*2048*(scale:ℤ)*1000000)*iTotal N g <
      (5000*787154)*(iDen N g)*g*listPrice p.heights)

theorem iHeatPass_iff (N g : ℕ) (p : Profile) (gp : 0<g) :
    iHeatPass N g p = true ↔ 0<listPrice p.heights ∧
      (1500*2048:ℚ)*scale*((9/250)*(33/20)*qUniform N g) <
        (787154/1000000)*(listPrice p.heights:ℚ) := by
  rw [iHeatPass,decide_eq_true_iff,iTotal_exact N g gp]
  apply and_congr_right
  intro _
  have gpq : 0 < (g:ℚ) := by exact_mod_cast gp
  have dp : 0 < (iDen N g:ℚ) := by simp only [iDen,Int.cast_mul,Int.cast_pow,Int.cast_ofNat,Int.cast_natCast]; positivity
  have den := mul_pos dp gpq
  have cross (A B : ℤ) : (A:ℚ)<B ↔ A<B := Int.cast_lt
  rw [← cross]
  push_cast
  field_simp
  constructor <;> intro v <;> linarith only [v]

theorem cert11_25 : iHeatPass 10 25 curve00=true := by decide +kernel
theorem cert11_26 : iHeatPass 10 26 curve00=true := by decide +kernel
theorem cert11_27 : iHeatPass 10 27 curve00=true := by decide +kernel
theorem cert11_28 : iHeatPass 10 28 curve00=true := by decide +kernel
theorem cert11_29 : iHeatPass 10 29 curve00=true := by decide +kernel
theorem cert11_30 : iHeatPass 10 30 curve01=true := by decide +kernel
theorem cert11_31 : iHeatPass 10 31 curve01=true := by decide +kernel
theorem cert11_32 : iHeatPass 10 32 curve02=true := by decide +kernel
theorem cert11_34 : iHeatPass 10 34 curve03=true := by decide +kernel
theorem cert11_35 : iHeatPass 10 35 curve03=true := by decide +kernel
theorem cert11_36 : iHeatPass 10 36 curve04=true := by decide +kernel
theorem cert11_37 : iHeatPass 10 37 curve04=true := by decide +kernel
theorem cert11_38 : iHeatPass 10 38 curve04=true := by decide +kernel
theorem cert11_39 : iHeatPass 10 39 curve04=true := by decide +kernel
theorem cert11_40 : iHeatPass 10 40 curve04=true := by decide +kernel
theorem cert11_41 : iHeatPass 10 41 curve04=true := by decide +kernel
theorem cert11_42 : iHeatPass 10 42 curve04=true := by decide +kernel
theorem cert11_43 : iHeatPass 10 43 curve04=true := by decide +kernel
theorem cert11_45 : iHeatPass 10 45 curve04=true := by decide +kernel
theorem cert11_46 : iHeatPass 10 46 curve04=true := by decide +kernel
theorem cert11_47 : iHeatPass 10 47 curve05=true := by decide +kernel
theorem cert11_48 : iHeatPass 10 48 curve05=true := by decide +kernel
theorem cert11_49 : iHeatPass 10 49 curve05=true := by decide +kernel
theorem cert11_50 : iHeatPass 10 50 curve05=true := by decide +kernel
theorem cert11_51 : iHeatPass 10 51 curve05=true := by decide +kernel
theorem cert11_52 : iHeatPass 10 52 curve05=true := by decide +kernel
theorem cert11_53 : iHeatPass 10 53 curve05=true := by decide +kernel
theorem cert11_54 : iHeatPass 10 54 curve05=true := by decide +kernel
theorem cert11_57 : iHeatPass 10 57 curve05=true := by decide +kernel
theorem cert11_58 : iHeatPass 10 58 curve05=true := by decide +kernel
theorem cert11_59 : iHeatPass 10 59 curve05=true := by decide +kernel
theorem cert11_60 : iHeatPass 10 60 curve05=true := by decide +kernel
theorem cert11_61 : iHeatPass 10 61 curve05=true := by decide +kernel
theorem cert11_62 : iHeatPass 10 62 curve05=true := by decide +kernel
theorem cert11_63 : iHeatPass 10 63 curve05=true := by decide +kernel
theorem cert11_64 : iHeatPass 10 64 curve05=true := by decide +kernel
theorem cert11_65 : iHeatPass 10 65 curve05=true := by decide +kernel
theorem cert11_71 : iHeatPass 10 71 curve05=true := by decide +kernel
theorem cert11_73 : iHeatPass 10 73 curve05=true := by decide +kernel
theorem cert11_74 : iHeatPass 10 74 curve05=true := by decide +kernel
theorem cert11_75 : iHeatPass 10 75 curve05=true := by decide +kernel
theorem cert11_76 : iHeatPass 10 76 curve06=true := by decide +kernel
theorem cert11_82 : iHeatPass 10 82 curve06=true := by decide +kernel
theorem cert11_84 : iHeatPass 10 84 curve06=true := by decide +kernel
theorem cert11_85 : iHeatPass 10 85 curve06=true := by decide +kernel
theorem cert11_86 : iHeatPass 10 86 curve06=true := by decide +kernel
theorem cert11_87 : iHeatPass 10 87 curve06=true := by decide +kernel
theorem cert11_98 : iHeatPass 10 98 curve06=true := by decide +kernel
theorem cert11_109 : iHeatPass 10 109 curve06=true := by decide +kernel
theorem cert11_120 : iHeatPass 10 120 curve06=true := by decide +kernel
theorem cert11_131 : iHeatPass 10 131 curve06=true := by decide +kernel
theorem cert12_25 : iHeatPass 11 25 curve07=true := by decide +kernel
theorem cert12_29 : iHeatPass 11 29 curve07=true := by decide +kernel
theorem cert12_31 : iHeatPass 11 31 curve08=true := by decide +kernel
theorem cert12_35 : iHeatPass 11 35 curve09=true := by decide +kernel
theorem cert12_37 : iHeatPass 11 37 curve09=true := by decide +kernel
theorem cert12_41 : iHeatPass 11 41 curve10=true := by decide +kernel
theorem cert12_43 : iHeatPass 11 43 curve10=true := by decide +kernel
theorem cert12_47 : iHeatPass 11 47 curve10=true := by decide +kernel
theorem cert12_59 : iHeatPass 11 59 curve11=true := by decide +kernel
theorem cert12_71 : iHeatPass 11 71 curve12=true := by decide +kernel
theorem cert13_25 : iHeatPass 12 25 curve13=true := by decide +kernel
theorem cert13_27 : iHeatPass 12 27 curve14=true := by decide +kernel
theorem cert13_28 : iHeatPass 12 28 curve14=true := by decide +kernel
theorem cert13_29 : iHeatPass 12 29 curve14=true := by decide +kernel
theorem cert13_30 : iHeatPass 12 30 curve14=true := by decide +kernel
theorem cert13_31 : iHeatPass 12 31 curve14=true := by decide +kernel
theorem cert13_32 : iHeatPass 12 32 curve14=true := by decide +kernel
theorem cert13_33 : iHeatPass 12 33 curve14=true := by decide +kernel
theorem cert13_34 : iHeatPass 12 34 curve14=true := by decide +kernel
theorem cert13_35 : iHeatPass 12 35 curve14=true := by decide +kernel
theorem cert13_36 : iHeatPass 12 36 curve14=true := by decide +kernel
theorem cert13_37 : iHeatPass 12 37 curve15=true := by decide +kernel
theorem cert13_38 : iHeatPass 12 38 curve15=true := by decide +kernel
theorem cert13_51 : iHeatPass 12 51 curve16=true := by decide +kernel
theorem cert14_25 : iHeatPass 13 25 curve17=true := by decide +kernel
theorem cert14_27 : iHeatPass 13 27 curve18=true := by decide +kernel
theorem cert14_29 : iHeatPass 13 29 curve19=true := by decide +kernel
theorem cert14_41 : iHeatPass 13 41 curve19=true := by decide +kernel
theorem cert15_26 : iHeatPass 14 26 curve19=true := by decide +kernel
theorem cert15_28 : iHeatPass 14 28 curve19=true := by decide +kernel
theorem cert15_29 : iHeatPass 14 29 curve19=true := by decide +kernel
theorem cert16_31 : iHeatPass 15 31 curve19=true := by decide +kernel

theorem all_integer_heat_pass : assignments.all (fun e => iHeatPass (e.1.1-1) e.1.2 e.2) = true := by
  simp only [assignments,List.all_cons,List.all_nil,Nat.reduceSub,Bool.true_and,cert11_25,cert11_26,cert11_27,cert11_28,cert11_29,cert11_30,cert11_31,cert11_32,cert11_34,cert11_35,cert11_36,cert11_37,cert11_38,cert11_39,cert11_40,cert11_41,cert11_42,cert11_43,cert11_45,cert11_46,cert11_47,cert11_48,cert11_49,cert11_50,cert11_51,cert11_52,cert11_53,cert11_54,cert11_57,cert11_58,cert11_59,cert11_60,cert11_61,cert11_62,cert11_63,cert11_64,cert11_65,cert11_71,cert11_73,cert11_74,cert11_75,cert11_76,cert11_82,cert11_84,cert11_85,cert11_86,cert11_87,cert11_98,cert11_109,cert11_120,cert11_131,cert12_25,cert12_29,cert12_31,cert12_35,cert12_37,cert12_41,cert12_43,cert12_47,cert12_59,cert12_71,cert13_25,cert13_27,cert13_28,cert13_29,cert13_30,cert13_31,cert13_32,cert13_33,cert13_34,cert13_35,cert13_36,cert13_37,cert13_38,cert13_51,cert14_25,cert14_27,cert14_29,cert14_41,cert15_26,cert15_28,cert15_29,cert16_31]

end Shellsort.JK.Spectrum