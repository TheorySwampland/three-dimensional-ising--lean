module

public import StressTensor.Affine.Collision.Window
public import StressTensor.Affine.Collision.Tangent
public import StressTensor.Affine.Norm.Spread.Regular
public import StressTensor.Affine.Norm.Spread.Separated
public import StressTensor.Affine.Posterior.Separation
public import UniqueCFT.Observation.Collision.Bound

/-! The moment bound under a fixed exterior law. The separation
threshold goes to zero at fixed mesh after applying the uniform branch
estimate. The exact cell sum then includes all ordered tuples. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT UniqueCFT.Lattice.Collision UniqueCFT.Mixing UniqueCFT.Contact
open IsingI.Harnack IsingI.BoxHit

open Observation.Collision Overlap MeasureTheory

variable {D : Finset Site} {s : ℕ} {ν : CriticalState} {o : Site} {b v : Site → ℝ}
    {g : Geometry} {Q H L c K C : ℝ} {Y : Type*} [MeasurableSpace Y]

theorem moment_integral (u : Tool ν) (q : Calibration ν g.s.γ L)
    (h : Plan u.b g.A L) (m : Spread.Data ν D b s o g.s.l Q) (hs : 1 ≤ (s : ℝ))
    (hH : 0 < H) (hv : ∀ i, |v i| ≤ H * s)
    (hl : ∀ i j, |v i - v j| ≤ H * latticeRadius (i - j))
    (hsupp : ∀ i, g.s.l * s / 2 ≤ (latticeRadius (i - o) : ℝ) → v i = 0)
    (j : Fin 3) {U : Y → Space D} {w : Y → State D → ℝ} (hu : Measurable U)
    (hw : Reweight ν D b s g.s.l o U w) (η : Measure Y) [IsProbabilityMeasure η]
    (hc : 0 < c) (hK : 1 ≤ K) (hQ : 1 ≤ Q)
    (hC : 1 ≤ C) (hL : labelConstant K c ≤ C) (hM : Q ^ 3 * u.costConstant q ≤ C)
    (hwin : ∀ N, g.Windows η (weights ν D b s g.s.l o U w)
      (field ν D s (Spread.site D s)) m.μ c K N) (n : ℕ) :
    let B := Norm.patch D s g.s.l o
    (∫ a, ∑ t : Fin n → ↥D, Norm.tangentMoment (weights ν D b s g.s.l o U w a)
        (Norm.innerSignal D b B) (Norm.innerDirection D b B (Norm.axis v j)) n t ^ 2 ∂η) ≤
      (4 * H * g.s.constant C ^ n * Real.sqrt (n.factorial : ℝ) * g.s.target n) ^ 2 := by
  let p := weights ν D b s g.s.l o U w
  have mp : ∀ ω, Measurable (fun a => p a ω) := hw.posterior_measurable hu
  have hp : ∀ a ω, 0 ≤ p a ω := hw.posterior_nonneg
  have h₁ : ∀ a, ∑ ω, p a ω = 1 := hw.total
  have hr := Spread.regular m η mp hp h₁ v j n
  have hgrid := GridData.layout (g := g) m h hs
  have hvel := GridData.velocity (g := g) m hs hH hv hl
  have hvol := GridData.volume (g := g) m hQ
  dsimp only
  refine (integral_congr_ae (μ := η) (Filter.Eventually.of_forall
    (tangent_sum m hgrid.pos v j p n))).trans_le ?_
  refine Posterior.derivative_square _ hr (m.separated n) ?_
  intro ε hε
  obtain ⟨N, hcov⟩ := g.s.covers_exists hε
  have hchan := Layout.channels u q hgrid Spread.site_mem hw hsupp j N
  exact hchan.bound hvel hr hcov (signal_skew ν D s (Spread.site D s) j)
    mp hp h₁ hc hK hC hL hM (hwin N) hvol

end StressTensor.Affine.Collision
end
