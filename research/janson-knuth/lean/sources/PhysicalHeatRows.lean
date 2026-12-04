import PhysicalIntegerRows

namespace Shellsort.JK.Spectrum
open Shellsort.JK.Tail Shellsort.JK.Tail.Tables
set_option maxHeartbeats 2000000

def heatPass (N g : ℕ) (p : Profile) : Bool :=
  decide ((1500*2048:ℚ)*scale*((9/250)*(33/20)*qUniform N g) < (listPrice p.heights:ℚ))

private theorem assigned_g_positive : assignments.all (fun e => decide (0<e.1.2))=true := by decide +kernel

theorem table_budget_margin {h g : ℕ} {p : Profile} (row : ((h,g),p) ∈ assignments) :
    0<listPrice p.heights ∧ (1500*2048:ℚ)*scale*((9/250)*(33/20)*qUniform (h-1) g) <
      (787154/1000000)*(listPrice p.heights:ℚ) := by
  have gp : 0<g := of_decide_eq_true (List.all_eq_true.mp assigned_g_positive ((h,g),p) row)
  exact (iHeatPass_iff (h-1) g p gp).mp (List.all_eq_true.mp all_integer_heat_pass ((h,g),p) row)

theorem table_heat_pass {h g : ℕ} {p : Profile} (row : ((h,g),p) ∈ assignments) :
    heatPass (h-1) g p = true := by
  have m := table_budget_margin row
  apply decide_eq_true
  exact m.2.trans_le (mul_le_of_le_one_left (by exact_mod_cast m.1.le) (by norm_num))

theorem all_heat_pass : assignments.all (fun e => heatPass (e.1.1-1) e.1.2 e.2) = true := by
  apply List.all_eq_true.mpr
  rintro ⟨⟨h,g⟩,p⟩ row
  exact table_heat_pass row

end Shellsort.JK.Spectrum