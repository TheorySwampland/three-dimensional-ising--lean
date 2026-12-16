module

public import UniqueCFT.Lattice.Report.Insertion.Even
public import UniqueCFT.Lattice.Report.Radial.Map

/-! Analytic coordinates in a stronger Banach norm. The compact
part only needs to cover inputs and their nearby physical outputs.
The coordinate map intertwines the two compact derivatives. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial

open Filter QFTModel.Ising3D
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A}

set_option synthInstance.maxHeartbeats 100000

structure AnalyticChart (D : Step P n w a) (B : BlockMap P n w a D.slot D.parameter)
    (q : Space P.menu.A) where
  E : Type
  [normed : NormedAddCommGroup E]
  [space : NormedSpace ℝ E]
  [complete : CompleteSpace E]
  J : E →L[ℝ] Space P.menu.A
  injective : Function.Injective J
  K : Set E
  compact : IsCompact K
  cover : B.domain ⊆ J '' K
  x : E
  mem : x ∈ K
  point : J x = q
  R : E → E
  analytic : AnalyticAt ℝ R x
  derivative : IsCompactOperator (fderiv ℝ R x)
  commute : ∀ h, J (fderiv ℝ R x h) = D.evenDerivative q (J h)
  agree : ∀ᶠ y in 𝓝 x, y ∈ K → J y ∈ B.domain → R y ∈ K ∧ J (R y) = B.step (J y)

attribute [instance] AnalyticChart.normed AnalyticChart.space AnalyticChart.complete

namespace AnalyticChart

variable {D : Step P n w a} {B : BlockMap P n w a D.slot D.parameter} {q : Space P.menu.A}
    (H : AnalyticChart D B q)

theorem fixed (hq : q ∈ B.domain) (hf : B.step q = q) : H.R H.x = H.x := by
  apply H.injective
  have hy : H.J H.x ∈ B.domain := H.point.symm ▸ hq
  rw [(H.agree.self_of_nhds H.mem hy).2,H.point,hf]

theorem kernel (y : H.E) (hy : H.J y = 0) :
    Tendsto (fun j : ℕ => (fderiv ℝ H.R H.x ^ j) y) atTop (𝓝 0) := by
  have he : y = 0 := H.injective (hy.trans (map_zero _).symm)
  simp only [he,map_zero]
  exact tendsto_const_nhds

end AnalyticChart
end UniqueCFT.Report.Radial
end
