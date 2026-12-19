module

public import StressTensor.IsingIII.EvenCurrent.Kelvin.Main
public import StressTensor.IsingIII.EvenCurrent.Geometry.Main
public import StressTensor.IsingIII.EvenCurrent.Frame.Main
public import StressTensor.IsingIII.RadialSpin.Odd.Rank.Shape.Column

/-! Special conformal transport of the full current on the cutoff annulus.
A single exterior reading works simultaneously for the leading vector
index, every remaining Cartesian index and all positions in the annulus. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenCurrent

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT UniqueCFT.Radial UniqueCFT.Observation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.IsingIII.RadialSpin StressTensor.IsingIII.RadialSpin.Odd
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ d : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)

/-- Insert the current with its first slot free, paired with a primary at
the origin and the exterior reading. -/
def current (hs : IsScaleCovariant μ Δ) (d : ℝ) {m : ℕ} (J : Rank.Index (m+1) → Space μ)
    (s : ℝ) (u : Space μ) (G : Ambient μ) (i : Fin 3) (v : Rank.Index m) (x : Point 2) : ℝ :=
  Odd.bind (insertAt hμ hs d (J (Fin.cons i v)) x s) (insertAt hμ hs Δ u 0 s) G

variable {m : ℕ} {J : Rank.Index (m+1) → Space μ}

theorem current_continuous (hs : IsScaleCovariant μ Δ) (hJ : ∀ v, Mode hs d (J v))
    (s : ℝ) (u : Space μ) (G : Ambient μ) (i : Fin 3) (v : Rank.Index m) :
    Continuous (current hμ hs d J s u G i v) :=
  bind_insert_continuous hμ hs (hJ (Fin.cons i v)) s _ _

/-- The transpose from the two Kelvin reflections gives the local frame
in precisely the order of the source indices after splitting the first slot. -/
theorem current_transform (hcf : IsConformalField μ Δ) {s : ℝ} {u : Space μ} {G : Ambient μ}
    (hc : Rank.Covariant hμ J) (hp : ∀ v, Primary hμ hcf.1 d (J v))
    (hs : 0 < s) (hb : s ≤ 1/1024) (hu : Primary hμ hcf.1 Δ u)
    (hG : G ∈ localSpace μ (outside 2)) :
    ∀ᶠ b : Point 2 in 𝓝 0, ∃ H ∈ localSpace μ (outside 1),
      ∀ x : Point 2, 1/8 < radius x → radius x < 1/4 → ∀ k v,
        current hμ hcf.1 d J s u H k v (specialMap b x) =
          specialDenom b x ^ d * ∑ j, localFrame b x k j *
            ∑ w, (∏ a, localFrame b x (v a) (w a)) * current hμ hcf.1 d J s u G j w x := by
  filter_upwards [special_read hμ hcf hs hb hu hG, eventually_regular] with b hread hreg
  obtain ⟨H, hH, he⟩ := hread
  refine ⟨H, hH, ?_⟩
  intro x hx hx' k v
  have hx₀ : x ≠ 0 := by rintro rfl; norm_num [radius] at hx
  have hD := hreg x hx'
  rw [current, he x hx hx' d _ (hp _), reflect_pair hμ hc hx₀ (kelvin_sub_ne hx₀ hD),
    householder_localFrame hx₀ hD, Rank.bind_insert_sum hμ hcf.1 (fun z => (hp z).mode)]
  congr 1
  rw [← Equiv.sum_comp (Fin.consEquiv (fun _ : Fin (m+1) => Fin 3)), Fintype.sum_prod_type]
  simp only [Fin.consEquiv_apply, Fin.prod_univ_succ, Fin.cons_zero, Fin.cons_succ,
    Matrix.transpose_apply, Finset.mul_sum, mul_assoc, current]

end StressTensor.IsingIII.EvenCurrent
end
