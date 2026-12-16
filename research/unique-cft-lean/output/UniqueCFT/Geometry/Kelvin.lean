module

public import Mathlib.Analysis.Complex.Basic
public import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Positivity

/-!
Planar restriction of inversion in the unit sphere. The transformation
is a homeomorphism away from zero. Windows are kept bounded on both
sides, and a uniform Lipschitz estimate holds on their closures.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Kelvin

open Set Bornology Metric
open scoped ComplexConjugate NNReal

def inv (z : ℂ) := (conj z)⁻¹

@[simp] theorem inv_zero : inv 0 = 0 := by simp [inv]

@[simp] theorem inv_inv (z : ℂ) : inv (inv z) = z := by simp [inv]

theorem involutive : Function.Involutive inv := inv_inv

theorem image_eq (U : Set ℂ) : inv '' U = inv ⁻¹' U :=
  congrFun involutive.image_eq_preimage_symm U

theorem preimage_preimage (U : Set ℂ) : inv ⁻¹' (inv ⁻¹' U) = U := by
  ext z
  simp

theorem continuousAt_inv {z : ℂ} (hz : z ≠ 0) : ContinuousAt inv z :=
  Complex.continuous_conj.continuousAt.inv₀ (by simpa using hz)

variable {U : Set ℂ}

theorem open_preimage (ho : IsOpen U) (hz : 0 ∉ closure U) : IsOpen (inv ⁻¹' U) := by
  apply isOpen_iff_mem_nhds.mpr
  intro z h
  have hn : z ≠ 0 := by
    rintro rfl
    exact hz (subset_closure (by simpa using h))
  exact (continuousAt_inv hn).preimage_mem_nhds (ho.mem_nhds h)

theorem closure_preimage (hb : IsBounded U) (hz : 0 ∉ closure U) :
    closure (inv ⁻¹' U) = inv ⁻¹' closure U := by
  rw [← image_eq, ← image_eq]
  have hn {z : ℂ} (h : z ∈ closure U) : z ≠ 0 := fun e => hz (e ▸ h)
  have hc : ContinuousOn inv (closure U) :=
    fun _ hx => (continuousAt_inv (hn hx)).continuousWithinAt
  refine Subset.antisymm (closure_minimal (image_mono subset_closure)
    (hb.isCompact_closure.image_of_continuousOn hc).isClosed) ?_
  rintro _ ⟨z,hz',rfl⟩
  exact mem_closure_image (continuousAt_inv (hn hz')) hz'

theorem zero_notMem (hb : IsBounded U) (hz : 0 ∉ closure U) :
    0 ∉ closure (inv ⁻¹' U) := by
  rw [closure_preimage hb hz,mem_preimage,inv_zero]
  exact hz

theorem clearance (hz : 0 ∉ closure U) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ z ∈ closure U, δ ≤ ‖z‖ := by
  obtain ⟨δ,hδ,hs⟩ := Metric.mem_nhds_iff.mp (isClosed_closure.isOpen_compl.mem_nhds hz)
  exact ⟨δ,hδ,fun z h => le_of_not_gt fun he =>
    (hs (mem_ball.mpr (by simpa using he))) h⟩

theorem bounded_preimage (hz : 0 ∉ closure U) : IsBounded (inv ⁻¹' U) := by
  obtain ⟨δ,hδ,hs⟩ := clearance hz
  rw [← image_eq,isBounded_iff_forall_norm_le]
  refine ⟨δ⁻¹,?_⟩
  rintro _ ⟨z,hz',rfl⟩
  rw [inv,norm_inv,Complex.norm_conj]
  exact inv_anti₀ hδ (hs z (subset_closure hz'))

theorem frontier_preimage (ho : IsOpen U) (hb : IsBounded U) (hz : 0 ∉ closure U) :
    frontier (inv ⁻¹' U) = inv ⁻¹' frontier U := by
  rw [frontier,frontier,ho.interior_eq,(open_preimage ho hz).interior_eq,
    closure_preimage hb hz,preimage_sdiff]

theorem lipschitz_closure (hz : 0 ∉ closure U) :
    ∃ K : ℝ≥0, LipschitzOnWith K inv (closure U) := by
  obtain ⟨δ,hδ,hs⟩ := clearance hz
  refine ⟨⟨(δ*δ)⁻¹,by positivity⟩,LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  have hn {z : ℂ} (h : z ∈ closure U) : conj z ≠ 0 :=
    norm_pos_iff.mp (by rw [Complex.norm_conj]; exact hδ.trans_le (hs _ h))
  rw [inv,inv,dist_inv_inv₀ (hn hx) (hn hy),Complex.dist_conj_conj,
    Complex.norm_conj,Complex.norm_conj]
  exact (div_le_div_of_nonneg_left dist_nonneg (mul_pos hδ hδ)
    (mul_le_mul (hs x hx) (hs y hy) hδ.le (norm_nonneg _))).trans_eq (div_eq_inv_mul _ _)

end UniqueCFT.Geometry.Kelvin
end
