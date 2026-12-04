import FourPolynomial

noncomputable section
namespace Shellsort.JK.ThreePhase

set_option maxRecDepth 100000
set_option maxHeartbeats 8000000

/-- Direct finite expansion in t, m and the two Fourier coordinates; no
integrality or probabilistic assumptions enter after taking factorial moments. -/
theorem first_identity (m t : ℝ) (z : Eisen) :
    54*momentB m t z 0 = 27*(B t+m*(1-tau t))*normE z := by
  norm_num [momentB, Fin.sum_univ_succ, Fin.succAbove, weightB,pivotB,whole,
    rot,differences,tau,B,normE,mulE,start,conjugate]
  ring

theorem j_identity (m t : ℝ) (z : Eisen) :
    54*(momentB m t z 1-momentB m t z 0) =
      radialB (9*(B t+3*m*(1-tau t)*u t)) (cJ m t) z 0 t := by
  norm_num [momentB,Fin.sum_univ_succ,Fin.succAbove,weightB,pivotB,whole,rot,differences,
    tau,B,normE,mulE,start,conjugate,radialB,cubeE,cJ,coeffE,u]
  ring

theorem h_identity (m t : ℝ) (z : Eisen) :
    54*(2*momentB m t z 1-momentB m t z 0-2*momentB m t z 2) =
      radialB (27*B t+3*m*(1-tau t)*(17-48*tau t)) (cH m t) z
        (6*(B t+2*m*tau t)) t := by
  norm_num [momentB,Fin.sum_univ_succ,Fin.succAbove,weightB,pivotB,whole,rot,differences,
    tau,B,normE,mulE,start,conjugate,radialB,cubeE,cH,coeffE]
  ring

end Shellsort.JK.ThreePhase
end
