module

public import UniqueCFT.Model.Report.JetRatio

/-! The projected scalar marking of the true chart derivative.
The calibration response disappears upon resampling one letter.
Both rotation and scalar extension remain explicit. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Radial.JetChart

open Null QFTModel.Ising3D Arc TensorProduct
open scoped TensorProduct

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {n : ℕ} {w : Weight} {a : P.menu.A}
    {D : Step P n w a} {B : BlockMap P n w a D.slot D.parameter}
    {q₀ : Space P.menu.A} (M : JetChart D B q₀)
    {A : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    (b : Base A) (q : A ⊗[ℝ] M.E)
    {H : Type} [AddCommGroup H] [Module ℝ H] [Module A H] [IsScalarTower ℝ A H]
    {L : Local A P.menu.A →ₗ[A] H} {C : Module.End A H}

set_option synthInstance.maxHeartbeats 100000
set_option maxHeartbeats 800000

def markChart (L : Local A P.menu.A →ₗ[A] H) : A ⊗[ℝ] M.E →ₗ[A] H :=
  (marked w a L).comp (M.J.toLinearMap.baseChange A)

omit [FiniteDimensional ℝ A] [Module ℝ H] [IsScalarTower ℝ A H] in
theorem markChart_apply (L : Local A P.menu.A →ₗ[A] H) (h : A ⊗[ℝ] M.E) :
    M.markChart L h = marked w a L (M.embedArc h) := rfl

variable (hq : coefficient b.residue.toLinearMap q = M.x)
    (hu : q₀ ∈ D.inputs) (hc : Resampling.RegularEnergy w a (M.embedArc q))
    (ho : Odd n) (hr : M.rotate.toLinearMap.baseChange A q = q)
    (hw : Posterior.WordLaw w a (M.embedArc q) (M.embedArc q) (report b D (M.embedArc q)))
    (hL : L (unit A P.menu.A) = 0)
    (ht : ∀ i V, L (shiftA A P.menu.A i V) = L V)
    (hs : ∀ V, L ((tableSpin P.menu.flip).baseChange A V) = L V)
    (hf : ∀ V, L (Posterior.reverse w a (M.embedArc q) (report b D (M.embedArc q)) V) = C (L V))
    (hl : ∀ m V, L (Resampling.project b w a (M.embedArc q) m V) = L V)

include hq hu hc ho hr hw hL ht hs hf hl

theorem mark_pure (h : M.E) :
    M.markChart L (taylorMap b q M.R (1 ⊗ₜ[ℝ] h)) =
      (n:A)^3 • C (M.markChart L (1 ⊗ₜ[ℝ] M.rotate h)) := by
  rw [markChart_apply,(M.rotated_ratio b q hq hu hc ho hr h).descend hL ht,marked_average hs]
  have hi : Resampling.realPart b (M.embedArc q) ∈ D.inputs := by rw [M.embed_base b q hq]; exact hu
  rw [Wide.marked_push b D _ _ hi hc ho hw ht hf hl]
  rw [markChart_apply,embedArc,LinearMap.baseChange_tmul,marked,LinearMap.comp_apply,
    LinearMap.baseChange_tmul]
  rfl

theorem mark_transfer (v : A ⊗[ℝ] M.E) :
    M.markChart L (taylorMap b q M.R v) =
      (n:A)^3 • C (M.markChart L (M.rotate.toLinearMap.baseChange A v)) := by
  induction v using TensorProduct.inductionOn with
  | tmul c h =>
    rw [tmul_eq_smul_one_tmul,map_smul,map_smul,map_smul,map_smul,map_smul,
      M.mark_pure b q hq hu hc ho hr hw hL ht hs hf hl,LinearMap.baseChange_tmul,
      smul_comm c]
    rfl
  | add v u hv hu =>
    simp only [map_add,smul_add,hv,hu]

theorem mark_intertwines :
    (M.markChart L).comp (taylorMap b q M.R) =
      ((n:A)^3 • C).comp ((M.markChart L).comp (M.rotate.toLinearMap.baseChange A)) :=
  LinearMap.ext (M.mark_transfer b q hq hu hc ho hr hw hL ht hs hf hl)

end UniqueCFT.Report.Radial.JetChart
end
