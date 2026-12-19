module

public import StressTensor.IsingIII.RealTime.Schur.Reconstruction
public import Mathlib.Analysis.InnerProductSpace.LinearPMap
import Mathlib.Tactic.Ring

/-! Absolute convergence of scalar matrix elements on the common domain.
Transposing the blocks and taking Hilbert adjoints realizes a formal
adjoint on the same domain. Real symmetric tests can therefore be
treated without choosing a self-adjoint extension. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Schur

open UniqueCFT.GNS.Spectrum UniqueCFT.Diamond.Domain Filter
open scoped InnerProductSpace Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {A B : ℕ → ℕ → E →L[ℂ] E}
    {K L : ℕ → ℝ} {x y : E}

def adjointBlock (A : ℕ → ℕ → E →L[ℂ] E) (i l : ℕ) := (A l i).adjoint

namespace Controlled

variable (hA : Controlled U A K) (hU : PositiveSpectrum U)

include hA

theorem adjoint : Controlled U (adjointBlock A) K where
  nonneg := hA.nonneg
  output i l x := by
    apply (Submodule.starProjection_eq_self_iff (K := Band.space U i)).mp
    change Band.proj U i ((A l i).adjoint x) = (A l i).adjoint x
    refine ext_inner_right ℂ fun y => ?_
    rw [Band.proj_inner, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left, hA.input]
  input i l x := by
    refine ext_inner_right ℂ fun y => ?_
    rw [adjointBlock, ContinuousLinearMap.adjoint_inner_left,
      ContinuousLinearMap.adjoint_inner_left, Band.proj_inner, Band.proj_eq_self (hA.output l i y)]
  bound N i l := by
    rw [adjointBlock, LinearIsometryEquiv.norm_map, growth_comm, gap_comm]
    exact hA.bound N l i

theorem matrix_bound (N i l : ℕ) (x y : E) :
    ‖⟪x, A i l y⟫_ℂ‖ ≤
      K N * growth i l / gap i l ^ N * ‖Band.proj U i x‖ * ‖Band.proj U l y‖ := by
  calc
    _ = ‖⟪Band.proj U i x, A i l y⟫_ℂ‖ := by
      rw [Band.proj_inner, Band.proj_eq_self (hA.output i l y)]
    _ ≤ ‖Band.proj U i x‖ * ‖A i l y‖ := norm_inner_le_norm _ _
    _ ≤ ‖Band.proj U i x‖ * (K N * growth i l / gap i l ^ N * ‖Band.proj U l y‖) :=
      mul_le_mul_of_nonneg_left (hA.apply_bound N i l y) (norm_nonneg _)
    _ = _ := by ring

include hU

/-- Weighted absolute convergence on the product. No regularity of
the left vector is needed. -/
theorem matrix_absolute (x : E) (hy : SmoothVector U y) (m : ℕ) :
    Summable (fun p : ℕ × ℕ => weight m p.1 * ‖⟪x, A p.1 p.2 y⟫_ℂ‖) ∧
      (∑' p : ℕ × ℕ, weight m p.1 * ‖⟪x, A p.1 p.2 y⟫_ℂ‖) ≤
        cost * K (m + 5) * ‖x‖ * ‖(Band.shift U)^[m + 3] y‖ := by
  have hp := Band.parseval hU x
  obtain ⟨hs, hb⟩ := bilinear (F := fun i l => ⟪x, A i l y⟫_ℂ) (m := m) (hA.nonneg (m + 5))
    (fun _ => norm_nonneg _) (fun _ => norm_nonneg _) hp.summable (smooth_weight hU hy (m + 3))
    (fun i l => hA.matrix_bound (m + 5) i l x y)
  rw [hp.tsum_eq, Real.sqrt_sq (norm_nonneg _), ← band_weight] at hb
  refine ⟨hs, hb.trans (mul_le_mul_of_nonneg_left ?_
    (mul_nonneg (mul_nonneg cost_pos.le (hA.nonneg _)) (norm_nonneg _)))⟩
  exact Real.sqrt_le_iff.mpr ⟨norm_nonneg _, Band.weight_le hU hy _⟩

theorem matrix_summable (x : E) (hy : SmoothVector U y) :
    Summable (Function.uncurry (fun i l => ⟪x, A i l y⟫_ℂ)) := by
  have hs := (hA.matrix_absolute hU x hy 0).1
  exact (unweight (F := fun i l => ⟪x, A i l y⟫_ℂ) hs).1.of_norm

theorem inner_right (x : E) (hy : SmoothVector U y) :
    ⟪x, reconstruct A y⟫_ℂ = ∑' i, ∑' l, ⟪x, A i l y⟫_ℂ := by
  refine ((innerSL ℂ x).hasSum (hA.hasSum hU hy)).tsum_eq.symm.trans ?_
  exact tsum_congr fun i => (innerSL ℂ x).map_tsum (hA.row_sum i y)

theorem inner_left (hx : SmoothVector U x) (y : E) :
    ⟪reconstruct A x, y⟫_ℂ = ∑' i, ∑' l, ⟪A i l x, y⟫_ℂ := by
  refine (((innerSL ℂ).flip y).hasSum (hA.hasSum hU hx)).tsum_eq.symm.trans ?_
  exact tsum_congr fun i => ((innerSL ℂ).flip y).map_tsum (hA.row_sum i x)

/-- Interchange the two band sums before passing a block to the other side. -/
theorem pairing (hB : Controlled U B L)
    (h : ∀ i l x y, ⟪x, A i l y⟫_ℂ = ⟪B l i x, y⟫_ℂ)
    (hx : SmoothVector U x) (hy : SmoothVector U y) :
    ⟪x, reconstruct A y⟫_ℂ = ⟪reconstruct B x, y⟫_ℂ := by
  rw [hA.inner_right hU x hy, hB.inner_left hU hx y]
  refine (hA.matrix_summable hU x hy).tsum_comm.symm.trans ?_
  exact tsum_congr fun l => tsum_congr fun i => h i l x y

theorem symmetric (h : ∀ i l x y, ⟪x, A i l y⟫_ℂ = ⟪A l i x, y⟫_ℂ)
    (hx : SmoothVector U x) (hy : SmoothVector U y) :
    ⟪x, reconstruct A y⟫_ℂ = ⟪reconstruct A x, y⟫_ℂ :=
  hA.pairing hU hA h hx hy

/-- Unbounded operator with the given smooth domain. -/
def op (hA : Controlled U A K) (hU : PositiveSpectrum U) : E →ₗ.[ℂ] E :=
  ⟨smoothDomain U, (smoothDomain U).subtype.comp (hA.act hU)⟩

theorem op_apply (x : (hA.op hU).domain) : hA.op hU x = reconstruct A x.val := rfl

theorem op_dense : Dense ((hA.op hU).domain : Set E) := dense_smoothDomain hU

theorem formal_adjoint (hB : Controlled U B L)
    (h : ∀ i l x y, ⟪x, A i l y⟫_ℂ = ⟪B l i x, y⟫_ℂ) :
    (hB.op hU).IsFormalAdjoint (hA.op hU) :=
  fun x y => (hA.pairing hU hB h x.property y.property).symm

theorem adjoint_pair :
    (hA.adjoint.op hU).IsFormalAdjoint (hA.op hU) :=
  hA.formal_adjoint hU hA.adjoint fun i l x y =>
    (ContinuousLinearMap.adjoint_inner_left (A i l) y x).symm

theorem op_symmetric (h : ∀ i l x y, ⟪x, A i l y⟫_ℂ = ⟪A l i x, y⟫_ℂ) :
    (hA.op hU).IsFormalAdjoint (hA.op hU) :=
  hA.formal_adjoint hU hA h

end Controlled
end StressTensor.IsingIII.RealTime.Schur
end
