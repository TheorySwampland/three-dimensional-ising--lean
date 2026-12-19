module

public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Transport.Column
import StressTensor.IsingIII.RadialSpin.Odd.Rank.Turn.Cons

/-! Rotation covariance of the constant and linear fluxes of a tensor
current paired with a reflection invariant scalar at the origin. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Rank

open MeasureTheory UniqueCFT.Radial QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    {n : ℕ} {J : Index (n+2) → Space μ} {χ : RealTest} {u : Space μ} {i j : Fin 3}

theorem constantFlux_rotate (hJ : Covariant hμ J) (hm : ∀ v, Mode hs d (J v))
    (hχ : Cutoff χ) (hv : ∀ w, reflect hμ w u = u) (s : ℝ) (G : Ambient μ)
    (hij : i < j) (t : ℝ) (v : Index (n+1)) :
    rotate i j t (constantFlux hμ hs d J s χ u (turnLp hμ i j t G)) v =
      constantFlux hμ hs d J s χ u G v := by
  have h := column_rotate hμ hs hJ hm hχ s (insertAt hμ hs Δ u 0 s) G
    (w := fun _ => 1) continuous_const hij t v
  rw [turnLp_center hμ hs hv] at h
  simpa only [rotate, constantFlux_column, Function.comp_def] using h

theorem linearFlux_rotate (hJ : Covariant hμ J) (hm : ∀ v, Mode hs d (J v))
    (hχ : Cutoff χ) (hv : ∀ w, reflect hμ w u = u) (s : ℝ) (G : Ambient μ)
    (hij : i < j) (t : ℝ) (v : Index (n+2)) :
    rotate i j t (linearFlux hμ hs d J s χ u (turnLp hμ i j t G)) v =
      linearFlux hμ hs d J s χ u G v := by
  obtain ⟨⟨a, z⟩, rfl⟩ := (Fin.consEquiv (fun _ : Fin (n+2) => Fin 3)).surjective v
  rw [Fin.consEquiv_apply, rotate_cons, linearFlux_column]
  let F := insertAt hμ hs Δ u 0 s
  let w : Fin 3 → Point 2 → ℝ := fun b x => planeTurn i j t x b
  have hw (b : Fin 3) : Continuous (w b) :=
    (continuous_apply b).comp (planeTurn_continuous i j t)
  have hc (b : Fin 3) :
      rotate i j t (fun v => linearFlux hμ hs d J s χ u (turnLp hμ i j t G) (Fin.cons b v)) z =
        column hμ hs d (fun k => J (Fin.cons k z)) s χ F G (w b) := by
    have h := column_rotate hμ hs hJ hm hχ s (insertAt hμ hs Δ u 0 s) G
      (continuous_apply b) hij t z
    rw [turnLp_center hμ hs hv] at h
    simpa only [rotate, linearFlux_column, Function.comp_def, F, w] using h
  have he := column_weight_sum hμ hs (fun k => hm (Fin.cons k z)) s hχ.compact F G hw
    (planeTurn i j t (axis a))
  simp only [w, planeTurn_coordinate] at he
  simpa only [smul_eq_mul, hc, w, F] using he.symm

end StressTensor.IsingIII.RadialSpin.Odd.Rank
end
