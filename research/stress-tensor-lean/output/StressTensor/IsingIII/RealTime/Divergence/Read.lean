module

public import StressTensor.IsingIII.RealTime.Divergence.Exterior
public import StressTensor.IsingIII.RealTime.Divergence.Buffer
public import StressTensor.IsingIII.RealTime.Divergence.Compression
import StressTensor.RadialAnalytic.Main
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! A single bounded map reads every small displacement of a stress
component between fixed planes. Analyticity here is in operator norm. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Divergence

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.Radial UniqueCFT.Coupling
open StressTensor.IsingIII.RadialSpin.Odd
open scoped Topology InnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (M : Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p)) {Δ : ℝ} (hs : IsScaleCovariant (Probe.law μ p) Δ)

def read (l r : ℝ) (x : Point 2) (b : ℝ) :
    Space (Probe.law μ p) →L[ℝ] (GNS.space R →L[ℂ] GNS.space R) :=
  compression M hμ (buffer hμ hs 3 x b) (buffer_bound hμ hs 3 b).choose_spec.1
    ((buffer_bound hμ hs 3 b).choose_spec.2 x) l r

theorem read_apply (l r : ℝ) (x : Point 2) (b : ℝ) (w : Space (Probe.law μ p)) :
    read M hμ hs l r x b w = segment M hμ
      (capped (buffer hμ hs 3 x b) w ((buffer_bound hμ hs 3 b).choose_spec.2 x)) l r := rfl

variable {z : ℝ → NormalizationFactor}
    {h : IsMagneticCFTLimit ν z μ R Δ} {ha : IsVanishingMesh a}
    (D : Source h p ha) {l r b ρ : ℝ} {x v : Point 2}

/-- The same real-linear map is valid for every tensor component. -/
theorem displaced (i j : Fin 3) (hb : 0 < b) (hle : b ≤ min (x 0 - l) (r - x 0))
    (hρ : 0 < ρ) (hh : ρ + radius v ≤ b) (hv : radius (rate b • v) < 1) :
    value D M l r i j (x + v) = read M (tangent h p ha) (Probe.scale h p) l r x b
      (fieldAt (tangent h p ha) (Probe.scale h p) 3 (D.W (component i j)) (rate b • v)) := by
  rw [read_apply]
  refine value_of_exterior D M i j hρ (shifted_gap hle hh) _ ?_
  intro F hF
  exact buffer_pair (tangent h p ha) (Probe.conformal h p) (D.tensor.mode _) hb hρ hh hv
    (localSpace_mono _ (outside hle) hF)

theorem near (i j : Fin 3) (hb : 0 < b) (hle : b ≤ min (x 0 - l) (r - x 0)) :
    value D M l r i j =ᶠ[𝓝 x] fun q =>
      read M (tangent h p ha) (Probe.scale h p) l r x b
        (fieldAt (tangent h p ha) (Probe.scale h p) 3 (D.W (component i j))
          (rate b • (q - x))) := by
  have h₁ : Continuous (fun q : Point 2 => b/2 + radius (q-x)) := by unfold radius; fun_prop
  have h₂ : Continuous (fun q : Point 2 => radius (rate b • (q-x))) := by unfold radius; fun_prop
  have ha₁ := (h₁.tendsto x).eventually_lt_const
    (show b/2 + radius (x-x) < b by simpa [radius_is_norm] using half_lt_self hb)
  have ha₂ := (h₂.tendsto x).eventually_lt_const
    (show radius (rate b • (x-x)) < 1 by simp [radius_is_norm])
  filter_upwards [ha₁, ha₂] with q hq hq'
  simpa only [add_sub_cancel] using displaced M D i j hb hle (half_pos hb) hq.le hq'

theorem analytic (i j : Fin 3) (hl : l < x 0) (hr : x 0 < r) :
    AnalyticAt ℝ (value D M l r i j) x := by
  let b := min (x 0 - l) (r - x 0)
  have hb : 0 < b := lt_min (sub_pos.mpr hl) (sub_pos.mpr hr)
  have hf : AnalyticAt ℝ (fun q : Point 2 => rate b • (q - x)) x :=
    (analyticAt_const (v := rate b)).fun_smul (analyticAt_id.sub (analyticAt_const (v := x)))
  have hi := (RadialAnalytic.fieldAt_analytic (tangent h p ha) (Probe.conformal h p)
    (D.tensor.mode (component i j))).fun_comp_of_eq hf (by simp)
  exact (((read M (tangent h p ha) (Probe.scale h p) l r x b).analyticAt _).fun_comp hi).congr
    (near M D i j hb le_rfl).symm

/-- A direction derivative at the center reads its descendant through
the same map, with a single common inverse-length prefactor. -/
theorem direction (i j : Fin 3) (hb : 0 < b) (hle : b ≤ min (x 0 - l) (r - x 0)) (v : Point 2) :
    HasLineDerivAt ℝ (value D M l r i j)
      (read M (tangent h p ha) (Probe.scale h p) l r x b
        (rate b • descendant (tangent h p ha) (Probe.scale h p) 3 v (D.W (component i j)))) x v := by
  have ht : HasDerivAt (fun s : ℝ => s * rate b) (rate b) 0 := by
    simpa only [one_mul] using (hasDerivAt_id' (0 : ℝ)).mul_const (rate b)
  have hd := (fieldAt_line_deriv (tangent h p ha) (Probe.conformal h p)
    (D.tensor.mode (component i j)) v).scomp_of_eq 0 ht (zero_mul (rate b)).symm
  have he := (read M (tangent h p ha) (Probe.scale h p) l r x b).hasFDerivAt.comp_hasDerivAt 0 hd
  have hq : Tendsto (fun s : ℝ => x + s • v) (𝓝 0) (𝓝 x) := by
    have hc : Continuous (fun s : ℝ => x + s • v) := by fun_prop
    simpa using hc.tendsto 0
  refine he.congr_of_eventuallyEq ?_
  filter_upwards [(near M D i j hb hle).comp_tendsto hq] with s hs'
  simpa only [Function.comp_apply, add_sub_cancel_left, smul_smul, mul_comm (rate b) s] using hs'

end StressTensor.IsingIII.RealTime.Divergence
end
