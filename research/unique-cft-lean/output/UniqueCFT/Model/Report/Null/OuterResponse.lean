module

public import UniqueCFT.Model.Report.Null.FarMarkedSum
public import UniqueCFT.Lattice.Report.Arc.Far.Window
public import UniqueCFT.Lattice.Report.Arc.Far.Uniform
public import UniqueCFT.Analysis.Rigidity.Profile.OuterSum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Removal of the outer cutoff on the original unexpanded density.
The degree of the polynomial cost is chosen before the outer
radius, and is uniform over all configurations in the window. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Null

open MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Lift
open _root_.UniqueCFT.Report.Radial (Step Weight Space)
open _root_.UniqueCFT.Radial (level finite_level)
open Rigidity.Profile (Cutoff site placeGrid exterior Grid)
open Arc (Mark Position)
open Arc.Far
open scoped Classical TensorProduct

variable {A Y E : Type} [CommRing A] [Algebra ℝ A] [FiniteDimensional ℝ A]
    {τ : Type*} [Fintype τ] {χ ζ : Position → ℝ} {r s : ℝ} {n : ℕ}

theorem response_rate {H C : ℝ} (hH : 1 ≤ H) (hC : 0 ≤ C)
    {A Q p : ℕ} (ha : Q+p ≤ A+1) :
    C * H^Q / (H*H^A) ≤ C/H^p := by
  have hp := zero_lt_one.trans_le hH
  rw [div_le_div_iff₀ (by positivity) (by positivity),mul_assoc,←pow_add,←pow_succ']
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hH ha) hC

theorem outer_response_marked [Fintype Y] [AddCommGroup E] [Module ℝ E] [FiniteDimensional ℝ E]
    {ℓ : Arc.Local A Y →ₗ[A] A} {V : Arc.Local A Y}
    (hn : 1 < n) (hℓ : Arc.MeanContinuous ℓ) (hV : Fourth ℓ V)
    (l : A →ₗ[ℝ] ℝ) (M : E →ₗ[ℝ] Arc.Local A Y) (Z : Module.End ℝ E)
    (v : τ → E) (hχ : Cutoff χ r) (hζ : Cutoff ζ s) (D : ℕ) :
    let J := fun k (y : Grid (τ × Fin 3)) =>
      Arc.Far.bundle (fun j => shiftA A Y (placeGrid y j) (M ((Z^k) (v j))))
    ∃ Q : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k (y : Grid (τ × Fin 3)) (ε S : ℝ),
      let x := site n k y
      let H := (n:ℝ)^k
      ‖x‖ ≤ H^D → 0 < ε → 1 ≤ H*S → ‖x‖ + r*ε ≤ S →
      |Entry.lattice n χ ζ (far_sample J ℓ l) V k y ε S -
        ∑' z, exterior χ x ε (site n k z) * far_sample J ℓ l V k y z| ≤ C * H^Q / (H*S) := by
  intro J
  obtain ⟨Q,C,hC,hq⟩ := hV.family hℓ l (Window.marks D hn M Z v)
  obtain ⟨K,hK,hu⟩ := hχ.outer_sum (ι := τ) ℝ hζ hn zero_lt_one
  refine ⟨Q,K*C,mul_nonneg hK hC,?_⟩
  intro k y ε S x H hx he hs hr
  let i : Arc.Far.Window τ n D := ⟨k,y,hx⟩
  have ht (z : Site) (hz : H*S < ‖Rigidity.Profile.realPoint z‖) :
      ‖far_sample J ℓ l V k y z‖ ≤ C * H^Q / ‖Rigidity.Profile.realPoint z‖^((3:ℝ)+1) := by
    have hp := zero_lt_one.trans_le (hs.trans hz.le)
    rw [Real.norm_eq_abs,show (3:ℝ)+1 = (4:ℕ) by norm_num,Real.rpow_natCast,
      le_div_iff₀' (by positivity)]
    exact hq i z
  have h₁ : 0 ≤ C*H^Q := by unfold H; positivity
  have h₂ := (hu k x ε S _ (far_sample J ℓ l V k y) he h₁ hs hr ht).2
  rw [Real.rpow_one,←mul_assoc,Real.norm_eq_abs] at h₂
  exact h₂

variable {ν : CriticalState} {p : NormalizationTest} {mesh : ℕ → ℝ} {μ : FieldLaw}
    {P : Protocol ν p} {w : Weight} {a : P.menu.A} {D : Step P n w a}
    {K : Kernel P.menu.A} {R Δ : ℝ} {good : ℕ → Prop}
    {B : Base A} [TopologicalSpace P.menu.A] [DiscreteTopology P.menu.A]
    [MeasurableSpace P.menu.A] [MeasurableSingletonClass P.menu.A]
    (hμ : IsSubsequentialScalingLimit ν p mesh μ) (hcf : IsConformalField μ Δ)
    (h : Fixed P D.slot μ n D.positive Δ K)
    (hs : Sound D μ Δ good) (hk : Eligible P D.slot μ K)
    (hf : Lift.step D μ Δ K =ᵐ[μ.toMeasure] K)
    (hL : Local K R) (hr : R < 1/2) (hn : 1 < n)
    (Q : ∀ e : ℝ, System B ((realMode hμ hcf h hs hk hf hL hr hn e).scalar A))
    (m : ∀ e, Marker (Q e))

set_option maxHeartbeats 650000
set_option synthInstance.maxHeartbeats 120000

theorem outer_response {ℓ : Arc.Local A P.menu.A →ₗ[A] A} {V : Arc.Local A P.menu.A}
    (hℓ : Arc.MeanContinuous ℓ) (hV : Fourth ℓ V) (l : A →ₗ[ℝ] ℝ)
    (Z : Module.End ℝ (Mark A ↥(level hcf.1 3))) (v : τ → Mark A ↥(level hcf.1 3))
    (hχ : Cutoff χ r) (hζ : Cutoff ζ s) :
    let J := outer_reading hμ hcf h hs hk hf hL hr hn Q m Z v
    ∃ Q' : ℕ, ∃ C : ℝ, 0 ≤ C ∧ ∀ k (y : Grid (τ × Fin 3)) (ε S : ℝ),
      let x := site n k y
      let H := (n:ℝ)^k
      ‖x‖ ≤ H → 0 < ε → 1 ≤ H*S → ‖x‖ + r*ε ≤ S →
      |Entry.lattice n χ ζ (far_sample J ℓ l) V k y ε S -
        ∑' z, exterior χ x ε (site n k z) * far_sample J ℓ l V k y z| ≤ C * H^Q' / (H*S) := by
  let _ := finite_level hμ hcf.1 3
  simpa only [pow_one] using! outer_response_marked hn hℓ hV l
    ((m 3).M.restrictScalars ℝ) Z v hχ hζ 1

end UniqueCFT.Report.Null
end
