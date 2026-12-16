module

public import UniqueCFT.Lattice.Strip.Window.Interior.Proxy
public import UniqueCFT.Entropy.Transfer.VectorRatio
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Centered complex representatives with a homogeneous norm bound

The representative is required to reproduce pairings with all outer
readings. In particular it reproduces the constant reading, so no separate
centering loss needs to be paid.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Transfer

open MeasureTheory Metric Entropy.Planar Entropy.Kosaki Coupling
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped InnerProductSpace

variable {μ : FieldLaw} {z : ℂ} {h M : ℝ} {v w : Lp ℂ 2 μ.toMeasure}

/-- A local representative only specifies its pairings on the exterior.
The full scalar field law is used for both the inner and outer readings. -/
structure Represents (μ : FieldLaw) (z : ℂ) (h : ℝ)
    (v w : Lp ℂ 2 μ.toMeasure) : Prop where
  local_mem : w ∈ lpMeas ℂ ℂ (localField (proxyBall z h)) 2 μ.toMeasure
  pair : ∀ y ∈ lpMeas ℂ ℂ (localField (farAbove z h)) 2 μ.toMeasure,
    ⟪y,w⟫_ℂ = ⟪y,v⟫_ℂ

theorem Represents.integral (hw : Represents μ z h v w) :
    (∫ ω, w ω ∂μ.toMeasure) = ⟪(vacuum globalGerm μ.toMeasure).val,v⟫_ℂ := by
  have he := hw.pair _ (vacuum (localField (farAbove z h)) μ.toMeasure).property
  refine Eq.trans ?_ he
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [vacuum_ae (localField (farAbove z h)) μ.toMeasure] with ω hω
  simp only [hω, RCLike.inner_apply, map_one, mul_one]

theorem Represents.smul (hw : Represents μ z h v w) (c : ℂ) :
    Represents μ z h (c • v) (c • w) := by
  refine ⟨Submodule.smul_mem _ _ hw.local_mem, ?_⟩
  intro y hy
  rw [inner_smul_right, inner_smul_right, hw.pair _ hy]

theorem Represents.far (hw : Represents μ z h v w) {d : ℝ} (hd : h ≤ d)
    {y : Lp ℂ 2 μ.toMeasure}
    (hy : y ∈ lpMeas ℂ ℂ (localField (farAbove z d)) 2 μ.toMeasure) :
    ⟪y,w⟫_ℂ = ⟪y,v⟫_ℂ := by
  apply hw.pair
  have hs : farAbove z d ⊆ farAbove z h :=
    fun _ hx => ⟨hx.1, (mul_le_mul_of_nonneg_left hd (by norm_num : (0 : ℝ) ≤ 7)).trans hx.2⟩
  exact mem_lpMeas_iff_aestronglyMeasurable.mpr
    ((mem_lpMeas_iff_aestronglyMeasurable.mp hy).mono (localField_mono hs))

theorem exists_plane_representative (ν : CriticalState) :
    ∃ P : ℝ, 1 ≤ P ∧
    ∀ {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw},
    IsSubsequentialScalingLimit ν p a μ → ∀ (D : Records μ) (z : ℂ) {h : ℝ}, 0 < h →
    ∀ T ∈ D.net (ball z h), ∃ w : Lp ℂ 2 μ.toMeasure,
      Represents μ z h (T (vacuum globalGerm μ.toMeasure)).val w ∧ ‖w‖ ≤ P * ‖T‖ := by
  obtain ⟨P, hp, H⟩ := StripWindow.Interior.exists_complex_proxy ν
  refine ⟨2*P, by linarith, ?_⟩
  intro p a μ hμ D z t ht T hT
  by_cases hz : T = 0
  · subst T
    exact ⟨0, ⟨Submodule.zero_mem _, fun y _ => by simp⟩, by simp⟩
  have hn := norm_pos_iff.mpr hz
  let c := (‖T‖ : ℂ)
  have hc : ‖c‖ = ‖T‖ := Complex.norm_real _ |>.trans (Real.norm_of_nonneg hn.le)
  have hne : c ≠ 0 := norm_pos_iff.mp (hc.symm ▸ hn)
  obtain ⟨_, _, ⟨Z⟩⟩ := exists_realization hμ
  obtain ⟨w, hw, hb, he⟩ := H Z D z ht (c⁻¹ • T)
    ((D.net _).toStarSubalgebra.smul_mem hT _)
  have hn' : ‖c⁻¹ • T‖ = 1 := by rw [norm_smul, norm_inv, hc, inv_mul_cancel₀ hn.ne']
  have hr : Represents μ z t ((c⁻¹ • T) (vacuum globalGerm μ.toMeasure)).val w := by
    refine ⟨hw, fun y hy => ?_⟩
    rw [← inner_conj_symm, he _ hy, inner_conj_symm]
  have hs := hr.smul c
  have hs' : c • ((c⁻¹ • T) (vacuum globalGerm μ.toMeasure)).val =
      (T (vacuum globalGerm μ.toMeasure)).val := by
    change c • c⁻¹ • (T (vacuum globalGerm μ.toMeasure)).val = _
    rw [smul_smul,
      mul_inv_cancel₀ hne, one_smul]
  rw [hs'] at hs
  refine ⟨_, hs, ?_⟩
  rw [norm_smul, hc]
  exact (mul_le_mul_of_nonneg_left hb hn.le).trans_eq (by rw [hn']; ring)

end UniqueCFT.Transfer
end
