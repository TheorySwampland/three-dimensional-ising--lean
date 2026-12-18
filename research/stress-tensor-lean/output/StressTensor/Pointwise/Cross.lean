module

public import StressTensor.Pointwise.Hankel
public import StressTensor.Pointwise.Lattice.Main
import Mathlib.Analysis.Complex.CauchyIntegral

/-! Bounded holomorphic continuation of a relative translation of two
separated clusters of point insertions. Both words may be empty. -/

@[expose] public section
noncomputable section
namespace StressTensor.Pointwise

open Filter Set Metric QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {K : MixedKernel} {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}

private theorem polarized (hm : HasSeparatedLimit ν z ℓ K) (he : Rigid K)
    (u v : PositiveWord) {t : ℝ} (ht : 0 ≤ t) :
    (packet K ![u,v] ![1,1] t - packet K ![u,v] ![1,-1] t) / 4 = ray K u v t := by
  simp only [packet, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ray_comm hm he v u ht]
  ring

private theorem norm_polarized (K : MixedKernel) (u v : PositiveWord) :
    (packet K ![u,v] ![1,1] 0 + packet K ![u,v] ![1,-1] 0) / 4 =
      (reflectedPairing K u u + reflectedPairing K v v) / 2 := by
  simp only [packet, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, ray_zero]
  ring

/-- The bound involves only the fixed reflected norms before the
translation. There are no lattice powers in it. -/
theorem ray_extension (hm : MovingLimit ν z ℓ K) (he : Rigid K) (hc : Primary.Regular K)
    (u v : PositiveWord) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z | 0 < z.re} ∧
      (∀ t : ℝ, 0 < t → G t = (ray K u v t : ℂ)) ∧
      ∀ z, 0 < z.re → ‖G z‖ ≤ (reflectedPairing K u u + reflectedPairing K v v) / 2 := by
  have H := packet_extension hm.separated (shift_bound hm) he hc ![u, v]
  obtain ⟨P, hP, hPt, hPb⟩ := H ![1,1]
  obtain ⟨M, hM, hMt, hMb⟩ := H ![1,-1]
  refine ⟨fun z => (P z - M z) / 4, (hP.sub hM).div_const _, ?_, ?_⟩
  · intro t ht
    dsimp only
    rw [hPt t ht, hMt t ht]
    exact_mod_cast polarized hm.separated he u v ht.le
  · intro ξ hξ
    rw [norm_div, Complex.norm_ofNat, ← norm_polarized K u v]
    exact div_le_div_of_nonneg_right ((norm_sub_le _ _).trans
      (add_le_add (hPb ξ hξ) (hMb ξ hξ))) (by norm_num)

/-- A positive buffer yields a disk centred at zero for both signs of
the additional displacement. -/
theorem ray_disk (hm : MovingLimit ν z ℓ K) (he : Rigid K) (hc : Primary.Regular K)
    (u v : PositiveWord) {δ : ℝ} :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G (ball 0 δ) ∧
      (∀ z ∈ ball 0 δ, ‖G z‖ ≤ (reflectedPairing K u u + reflectedPairing K v v) / 2) ∧
      ∀ t : ℝ, |t| < δ → G t = (ray K u v (t + δ) : ℂ) := by
  obtain ⟨F, hF, hFt, hFb⟩ := ray_extension hm he hc u v
  have hg (ξ : ℂ) (hξ : ξ ∈ ball 0 δ) : 0 < (ξ + (δ : ℂ)).re := by
    have he' := (Complex.abs_re_le_norm ξ).trans_lt (mem_ball_zero_iff.mp hξ)
    rw [Complex.add_re, Complex.ofReal_re]
    linarith [(abs_lt.mp he').1]
  refine ⟨fun ξ => F (ξ + (δ : ℂ)), hF.comp (differentiable_id.add_const _).differentiableOn hg,
    fun ξ hξ => hFb _ (hg ξ hξ), fun t ht => ?_⟩
  dsimp only
  rw [← Complex.ofReal_add]
  exact hFt _ (by linarith [(abs_lt.mp ht).1])

end StressTensor.Pointwise
end
