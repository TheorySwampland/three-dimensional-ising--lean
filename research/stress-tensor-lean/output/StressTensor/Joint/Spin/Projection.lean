module

public import StressTensor.Joint.Spin.Test
public import StressTensor.Joint.Spin.Average
public import StressTensor.Kernel.Lift
import StressTensor.Joint.Envelope
import NonzeroQFT.Magnetization

/-! Testing against all readings of an exterior record is equivalent to
controlling its projection. In particular no measurability of the chosen
point representative in the continuum is presumed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint

open MeasureTheory Filter Submodule QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT.Transfer UniqueCFT.Coupling UniqueCFT.Mixing
open UniqueCFT.Entropy UniqueCFT.Entropy.Kosaki
open ConstructiveQFT.Model.Ising3D.ScalingLimit (continuous_rawMagnetization latticeRadius_eq_zero)
open scoped RealInnerProductSpace Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {η μ : FieldLaw} {z : ℝ → NormalizationFactor}
    {ρ ε Δ : ℝ} {R : WightmanFamily 2} {j : ℕ} {o : ℕ → Site} {x : Point 2}

theorem norm_projection_of_pair (w : Realization ν p a η)
    {v : Lp ℝ 2 (law η)} {F : SpinConfiguration → ℝ} {S : Finset Site}
    (he : 0 ≤ ε) (hm : Measurable F) (hv : v =ᵐ[law η] fun ω => F (w.spin j ω))
    (hb : ∀ H : SpinConfiguration → ℝ, SpinLocal S H →
      |∫ σ, F σ * H σ ∂ν.val.toMeasure| ≤ ε * ∫ σ, |H σ| ∂ν.val.toMeasure) :
    ‖(spinSpace (w.measure j) S).starProjection v‖ ≤ ε := by
  let P := spinSpace (w.measure j) S
  let u := P.starProjection v
  have hu : u ∈ P := P.starProjection_apply_mem _
  obtain ⟨g, hg⟩ := recordSpace_read (measurable_record (w.measure j) S) u hu
  let H := g ∘ readPattern S
  have hl : SpinLocal S H := fun σ τ h => congrArg g (reads_pattern _ σ τ h)
  have hH : u =ᵐ[law η] fun ω => H (w.spin j ω) := hg
  have hs : (∫ σ, H σ ^ 2 ∂ν.val.toMeasure) = ‖u‖ ^ 2 := by
    simp only [sq]
    rw [← inner_of_sample (w.measure j) (Reads.measurable hl) (Reads.measurable hl) hH hH,
      real_inner_self_eq_norm_sq, sq]
  have hp : ⟪v, u⟫ = ‖u‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq]
    exact sub_eq_zero.mp (by rw [← inner_sub_left]; exact starProjection_inner_eq_zero v u hu)
  rw [inner_of_sample (w.measure j) hm (Reads.measurable hl) hv hH] at hp
  have ht := (le_abs_self _).trans ((hb H hl).trans
    (mul_le_mul_of_nonneg_left
      (UniqueCFT.Observation.integral_abs_le_of_sq (hl.memLp_two ν.val) (norm_nonneg _) hs.le) he))
  rw [hp, sq] at ht
  change ‖u‖ ≤ ε
  rcases (norm_nonneg u).eq_or_lt with h | h
  · exact h.symm.le.trans he
  exact le_of_mul_le_mul_right ht h

theorem pull_exterior (w : Realization ν p a η) (z : ℝ → NormalizationFactor)
    (o : ℕ → Site) (ρ : ℝ) (j : ℕ) :
    pull w j ρ (magnetic_local z (a j) (o j)) =
      (spinSpace (w.measure j) (Kernel.outer a o ρ j)).starProjection
        (Kernel.lift w j (Mirror.reading ν (magnetic_local z (a j) (o j)))) := by
  have hs : SpinLocal {o j} (magnetic z (a j) (o j)) := by
    intro σ τ h
    simp only [magnetic, spinValue, h _ (Finset.mem_singleton_self _)]
  have hsub : ({o j} : Finset Site) ⊆ Kernel.inner a o ρ j := by
    intro i hi
    rw [Finset.mem_singleton.mp hi, Kernel.mem_inner, sub_self,
      latticeRadius_eq_zero.mpr rfl]
    exact Nat.zero_le _
  exact (Kernel.projection_shell w hs
    (Kernel.lift_ae w j (Mirror.reading_ae ν (magnetic_local z (a j) (o j)))) hsub le_rfl).symm

theorem pull_close (w : Realization ν p a η)
    {f : RealTest} {u : Lp ℝ 2 (law η)}
    (hu : u =ᵐ[law η] fun ω => (z (a j) : ℝ) * rawMagnetization (a j) (w.spin j ω) f)
    (hε : 0 ≤ ε)
    (hb : ∀ H : SpinConfiguration → ℝ, SpinLocal (Kernel.outer a o ρ j) H →
      |∫ σ, (magnetic z (a j) (o j) σ - (z (a j) : ℝ) * rawMagnetization (a j) σ f) *
        H σ ∂ν.val.toMeasure| ≤ ε * ∫ σ, |H σ| ∂ν.val.toMeasure) :
    dist (pull w j ρ (magnetic_local z (a j) (o j)))
      ((spinSpace (w.measure j) (Kernel.outer a o ρ j)).starProjection u) ≤ ε := by
  rw [dist_eq_norm, pull_exterior, ← map_sub]
  have hf := magnetic_local z (a j) (o j)
  refine norm_projection_of_pair w hε ?_ ?_ hb
  · exact (Reads.measurable hf).sub (measurable_const.mul
      ((continuous_eval_const f).measurable.comp (continuous_rawMagnetization (w.limit.1.1 j)).measurable))
  filter_upwards [hu, Lp.coeFn_sub (Kernel.lift w j (Mirror.reading ν hf)) u,
    Kernel.lift_ae w j (Mirror.reading_ae ν hf)] with ω h₁ h₂ h₃
  rw [h₂, Pi.sub_apply, h₃, h₁]

end StressTensor.Joint
end
