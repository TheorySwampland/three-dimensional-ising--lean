module

public import StressTensor.IsingIII.EvenPair.Decay.Reading
import Mathlib.Tactic.Positivity

/-! Short positive-time cross terms with an isolated center. The
single leg may lie at either endpoint of the pair. Two double waves
may have an entire endpoint in common. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair

open Filter MeasureTheory UniqueCFT UniqueCFT.Radial UniqueCFT.Coupling
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology InnerProductSpace

open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT.Diamond.Domain.Magnetic
open StressTensor.IsingIII.EvenPair.Finite (Decays)
open Decay

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    {Δ : ℝ} (hs : IsScaleCovariant (Probe.law μ p) Δ)
    {m : Space (Probe.law μ p)} {X Y Z : Plane.Place}

theorem Decay.magnetic_level (hm : Mode hs Δ m) : m ∈ level hs Δ := by
  apply Module.End.mem_eigenspace_iff.mpr
  simpa using hm 1 zero_le_one

theorem Decay.complex_eq (X : Plane.Place) (b : level hs (2*Δ) × level hs (2*Δ)) :
    complexSingle M hμ hs X b =
      singleWave M hμ hs X b.1 + Complex.I • singleWave M hμ hs X b.2 := rfl

variable (hΔ : 0 < Δ)
include hΔ

theorem Decay.real_cross (hxy : X ≠ Y) (b c : level hs (2*Δ)) :
    Decays (fun t : ℝ => t^(2*Δ)) (singleWave M hμ hs X b) (singleWave M hμ hs Y c) := by
  have hd : 0 < 2*Δ := by positivity
  have hx := front_centered hμ hs hd b.property X
  have hy := (front_centered hμ hs hd c.property Y).reflected hμ
  exact Reads.decays M hμ (single_reads M hμ hs X b) (single_reads M hμ hs Y c)
    (hx.inner_zero hμ hs hΔ (hy.remote (site_ne hxy)))

theorem single_single_decay (hxy : X ≠ Y)
    (b c : level hs (2*Δ) × level hs (2*Δ)) :
    Decays (fun t : ℝ => t^(2*Δ))
      (complexSingle M hμ hs X b) (complexSingle M hμ hs Y c) := by
  rw [complex_eq, complex_eq]
  have h (z : level hs (2*Δ)) := (real_cross M hμ hs hΔ hxy z c.1).add_right
    ((real_cross M hμ hs hΔ hxy z c.2).smul_right Complex.I)
  exact (h b.1).add_left ((h b.2).smul_left Complex.I)

theorem Decay.double_real (hm : Mode hs Δ m) (hxy : X ≠ Y)
    (Z : Plane.Place) (b : level hs (2*Δ)) :
    Decays (fun t : ℝ => t^(2*Δ)) (doubleWave M hμ hs m X Y) (singleWave M hμ hs Z b) := by
  apply Reads.decays M hμ (double_reads M hμ hs hm hxy) (single_reads M hμ hs Z b)
  have hx := front_centered hμ hs hΔ (magnetic_level hs hm) X
  have hy := front_centered hμ hs hΔ (magnetic_level hs hm) Y
  have hz := (front_centered hμ hs (by positivity : 0 < 2*Δ) b.property Z).reflected hμ
  by_cases h : X = Z
  · subst Z
    exact hy.product_zero' hμ hs hΔ (hx.remote (site_ne hxy.symm)) (hz.remote (site_ne hxy.symm))
  exact hx.product_zero hμ hs hΔ (hy.remote (site_ne hxy)) (hz.remote (site_ne h))

theorem double_single_decay (hm : Mode hs Δ m) (hxy : X ≠ Y)
    (Z : Plane.Place) (b : level hs (2*Δ) × level hs (2*Δ)) :
    Decays (fun t : ℝ => t^(2*Δ))
      (doubleWave M hμ hs m X Y) (complexSingle M hμ hs Z b) := by
  rw [complex_eq]
  exact (double_real M hμ hs hΔ hm hxy Z b.1).add_right
    ((double_real M hμ hs hΔ hm hxy Z b.2).smul_right Complex.I)

theorem double_double_decay (hm : Mode hs Δ m) (hxy : X ≠ Y) (hxz : X ≠ Z) (hyz : Y ≠ Z) :
    Decays (fun t : ℝ => t^(2*Δ))
      (doubleWave M hμ hs m X Y) (doubleWave M hμ hs m X Z) := by
  apply Reads.decays M hμ (double_reads M hμ hs hm hxy) (double_reads M hμ hs hm hxz)
  have hx := front_centered hμ hs hΔ (magnetic_level hs hm) X
  have hy := front_centered hμ hs hΔ (magnetic_level hs hm) Y
  have hz := front_centered hμ hs hΔ (magnetic_level hs hm) Z
  have hr := ((hx.reflected hμ).remote (site_ne hxy.symm)).packet
    ((hz.reflected hμ).remote (site_ne hyz))
  refine (hy.product_zero' hμ hs hΔ (hx.remote (site_ne hxy.symm)) hr).congr' ?_
  filter_upwards [hx.bound.capped] with t ht
  rw [reflect_packet hμ ht]

theorem double_bounded (hm : Mode hs Δ m) (hxy : X ≠ Y) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖t^(2*Δ) • doubleWave M hμ hs m X Y t‖ ≤ C :=
  Reads.bound M hμ (double_reads M hμ hs hm hxy)
    ((front_centered hμ hs hΔ (magnetic_level hs hm) X).bound.packet
      (front_centered hμ hs hΔ (magnetic_level hs hm) Y).bound)

theorem single_bounded (X : Plane.Place) (b : level hs (2*Δ) × level hs (2*Δ)) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖t^(2*Δ) • complexSingle M hμ hs X b t‖ ≤ C := by
  have hd : 0 < 2*Δ := by positivity
  have h (u : level hs (2*Δ)) := Reads.bound M hμ (single_reads M hμ hs X u)
    (front_centered hμ hs hd u.property X).bound
  obtain ⟨A, ha, hA⟩ := h b.1
  obtain ⟨C, hc, hC⟩ := h b.2
  refine ⟨A+C, add_nonneg ha hc, ?_⟩
  filter_upwards [hA, hC] with t ht ht'
  rw [complex_eq, Pi.add_apply, Pi.smul_apply, smul_add, smul_comm (t^(2*Δ)) Complex.I]
  refine (norm_add_le _ _).trans (add_le_add ht ?_)
  rwa [norm_smul, Complex.norm_I, one_mul]

theorem Decay.constant_right {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E]
    {f : ℝ → E}
    (hf : ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖t^(2*Δ) • f t‖ ≤ C) (u : E) :
    Decays (fun t : ℝ => t^(2*Δ)) f (fun _ => u) := by
  obtain ⟨C, _, h⟩ := hf
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hd : 0 < 2*Δ := by positivity
  have hl := ((ht.rpow_const (Or.inr hd.le)).smul_const u).norm.const_mul C
  rw [Real.zero_rpow hd.ne', zero_smul, norm_zero, mul_zero] at hl
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall fun _ => norm_nonneg _) ?_ hl
  exact h.mono fun t hb => (norm_inner_le_norm (𝕜 := ℂ) _ _).trans
    (mul_le_mul_of_nonneg_right hb (norm_nonneg _))

theorem double_const_decay (hm : Mode hs Δ m) (hxy : X ≠ Y) (u : GNS.space R) :
    Decays (fun t : ℝ => t^(2*Δ)) (doubleWave M hμ hs m X Y) (fun _ => u) :=
  constant_right hΔ (double_bounded M hμ hs hΔ hm hxy) u

theorem single_const_decay (X : Plane.Place) (b : level hs (2*Δ) × level hs (2*Δ))
    (u : GNS.space R) :
    Decays (fun t : ℝ => t^(2*Δ)) (complexSingle M hμ hs X b) (fun _ => u) :=
  constant_right hΔ (single_bounded M hμ hs hΔ X b) u

#check @Decay.magnetic_level
#print axioms Decay.magnetic_level
#check @Decay.complex_eq
#print axioms Decay.complex_eq
#check @Decay.real_cross
#print axioms Decay.real_cross
#check @single_single_decay
#print axioms single_single_decay
#check @Decay.double_real
#print axioms Decay.double_real
#check @double_single_decay
#print axioms double_single_decay
#check @double_double_decay
#print axioms double_double_decay
#check @double_bounded
#print axioms double_bounded
#check @single_bounded
#print axioms single_bounded
#check @Decay.constant_right
#print axioms Decay.constant_right
#check @double_const_decay
#print axioms double_const_decay
#check @single_const_decay
#print axioms single_const_decay

end StressTensor.IsingIII.EvenPair
end
