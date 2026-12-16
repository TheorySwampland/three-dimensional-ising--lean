module

public import UniqueCFT.Lattice.TwoPoint.Profile
import IsingI.Auxiliary
import IsingI.Moments
import IsingI.Comparison
import Mathlib.Tactic.Linarith

/-! A uniformly short displacement is negligible relative to a long
two-point leg. A contradiction sequence has a subsequential field limit
and a limiting direction on the unit sphere. The original and displaced
legs converge to the same strictly positive two-point reading. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Fusion

open Filter Metric QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (spinCorrelation latticeRadius latticeRadius_cast latticeRadius_eq_zero)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.CriticalState (spinCorrelation_nonneg)
open scoped Topology

theorem scaled_norm {a : ℝ} (ha : 0 < a) (x : Site) :
    ‖latticePoint a x‖ = a * (latticeRadius x : ℝ) := by
  have he : latticePoint a x = a • latticePoint 1 x := by
    ext i
    simp [latticePoint]
  rw [he,norm_smul,Real.norm_eq_abs,abs_of_pos ha,latticeRadius_cast]
  rfl

private theorem normalized_shift {u v : ℕ → Site} {a : ℕ → ℝ} {x : Point 2}
    (hu : Tendsto (fun j => latticePoint (a j) (u j)) atTop (𝓝 0))
    (hv : Tendsto (fun j => latticePoint (a j) (v j)) atTop (𝓝 x)) :
    Tendsto (fun j => latticePoint (a j) (v j - u j)) atTop (𝓝 x) := by
  have ht := hv.sub hu
  rw [sub_zero] at ht
  refine ht.congr fun j => ?_
  ext i
  simp [latticePoint,mul_sub]

private theorem contradiction_of_short_shifts (ν : CriticalState) {ε : ℝ} (hε : 0 < ε)
    {u v : ℕ → Site} {a : ℕ → ℝ} (ha : IsVanishingMesh a)
    (hu : Tendsto (fun j => latticePoint (a j) (u j)) atTop (𝓝 0))
    (hv : ∀ j, ‖latticePoint (a j) (v j)‖ = 1)
    (hf : ∀ j, ε * spinCorrelation ν (v j) <
      |spinCorrelation ν (v j - u j) - spinCorrelation ν (v j)|) : False := by
  obtain ⟨x,hx,ψ,hψ,hx'⟩ := (isCompact_sphere (0 : Point 2) 1).tendsto_subseq
    (x := fun j => latticePoint (a j) (v j)) (fun j => by
      simpa only [mem_sphere,dist_zero_right] using hv j)
  have hx0 : x ≠ 0 := by
    intro he
    simp [he] at hx
  have ha' : IsVanishingMesh (a ∘ ψ) :=
    ⟨fun j => ha.1 _,ha.2.comp hψ.tendsto_atTop⟩
  obtain ⟨φ,μ,hφ,hμ⟩ := IsingI.exists_weakly_convergent_subsequence ν IsingI.selectionTest _ ha'
  obtain ⟨K,hK⟩ := EuclideanField.subsequential_limit_has_correlation_kernel ν
    IsingI.selectionTest _ μ hμ
  have hp : 0 < K 2 ![0,x] := by
    rw [radial_pair hμ hK hx0.symm,sub_zero]
    exact TwoPoint.radial_pos hμ hK (radius_pos_of_ne _ hx0)
  let τ := ψ ∘ φ
  have hu' := hu.comp (hψ.tendsto_atTop.comp hφ.tendsto_atTop)
  have hv' := hx'.comp hφ.tendsto_atTop
  have h₁ := tendsto_lattice_two_point hμ hK hx0 (u := v ∘ τ) hv'
  have h₂ := tendsto_lattice_two_point hμ hK hx0 (u := fun j => v (τ j) - u (τ j))
    (normalized_shift (a := (a ∘ ψ) ∘ φ) (u := u ∘ τ) (v := v ∘ τ) hu' hv')
  have h₃ := (h₂.sub h₁).abs
  rw [sub_self,abs_zero] at h₃
  apply (mul_pos hε hp).not_ge
  apply le_of_tendsto_of_tendsto (h₁.const_mul ε) h₃
  filter_upwards with j
  simp only [Function.comp_apply]
  rw [← sub_div,abs_div,abs_of_nonneg (sq_nonneg (normalization ν IsingI.selectionTest (a (ψ (φ j))))),
    ← mul_div_assoc]
  exact div_le_div_of_nonneg_right (hf (τ j)).le (sq_nonneg _)

/-- Uniform relative comparison at an arbitrary long separation. Neither
a critical exponent nor uniqueness of the continuum field is assumed. -/
theorem relative_leg (ν : CriticalState) {ε : ℝ} (hε : 0 < ε) :
    ∃ D : ℕ, 1 ≤ D ∧ ∀ u v : Site, D * latticeRadius u ≤ latticeRadius v →
      |spinCorrelation ν (v-u) - spinCorrelation ν v| ≤ ε * spinCorrelation ν v := by
  by_contra! hf
  choose u v hdist hbad using fun j : ℕ => hf (j+1) (by omega)
  have hu (j : ℕ) : 1 ≤ latticeRadius (u j) := by
    by_contra! h
    have hz := latticeRadius_eq_zero.mp (Nat.eq_zero_of_le_zero (Nat.le_of_lt_succ h))
    have hb := hbad j
    rw [hz,sub_zero,sub_self,abs_zero] at hb
    exact hb.not_ge (mul_nonneg hε.le (spinCorrelation_nonneg ν _))
  have hv (j : ℕ) : j+1 ≤ latticeRadius (v j) :=
    (Nat.le_mul_of_pos_right _ (hu j)).trans (hdist j)
  have hv' (j) : 0 < (latticeRadius (v j) : ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le
    (Nat.succ_pos _) (hv j))
  let a (j : ℕ) := (latticeRadius (v j) : ℝ)⁻¹
  have ha : IsVanishingMesh a := by
    have ht : Tendsto (fun j => latticeRadius (v j)) atTop atTop :=
      tendsto_atTop_mono (fun j => (Nat.le_succ _).trans (hv j)) tendsto_id
    exact ⟨fun j => inv_pos.mpr (hv' j),
      tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.comp ht)⟩
  apply contradiction_of_short_shifts ν hε (u := u) (v := v) ha _ _ hbad
  · apply tendsto_zero_iff_norm_tendsto_zero.mpr
    refine squeeze_zero (fun _ => norm_nonneg _) ?_ tendsto_one_div_add_atTop_nhds_zero_nat
    intro j
    rw [scaled_norm (ha.1 j)]
    change (latticeRadius (v j) : ℝ)⁻¹ * _ ≤ _
    rw [← div_eq_inv_mul,div_le_div_iff₀ (hv' j) (by positivity),one_mul,mul_comm]
    exact_mod_cast hdist j
  · intro j
    rw [scaled_norm (ha.1 j)]
    exact inv_mul_cancel₀ (hv' j).ne'

end UniqueCFT.Fusion
end
