module

public import QFTModel.Ising3D.Definition
public import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Smooth cutoffs preserve the original closed support, and the removed
strip has a single positive majorant stable under short translations. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.PlaneRemoval

open Metric QFTInfra.Foundation QFTModel.Ising3D

theorem exists_majorant (f : RealTest) (hf : HasCompactSupport ⇑f) :
    ∃ F G : RealTest, HasCompactSupport ⇑F ∧ (∀ x, |f x| ≤ F x) ∧
      ∀ v : Point 2, dist v 0 ≤ 1 → ∀ x, F (x - v) ≤ G x := by
  obtain ⟨r, hr⟩ := hf.isCompact.isBounded.subset_closedBall 0
  obtain ⟨C, hC⟩ := hf.exists_bound_of_continuous f.continuous
  have hc : 0 ≤ C := (norm_nonneg _).trans (hC 0)
  let R := |r| + 1
  have hR : 0 < R := by unfold R; positivity
  let b : ContDiffBump (0 : Point 2) := ⟨R, R + 1, hR, by linarith⟩
  let d : ContDiffBump (0 : Point 2) := ⟨R + 2, R + 3, by linarith, by linarith⟩
  have hB : HasCompactSupport (fun x => C * b x) := b.hasCompactSupport.mul_left
  have hD : HasCompactSupport (fun x => C * d x) := d.hasCompactSupport.mul_left
  refine ⟨hB.toSchwartzMap (contDiff_const.mul b.contDiff),
    hD.toSchwartzMap (contDiff_const.mul d.contDiff), hB, ?_, ?_⟩
  · intro x
    change |f x| ≤ C * b x
    by_cases hx : f x = 0
    · rw [hx, abs_zero]
      exact mul_nonneg hc b.nonneg
    have hxr := mem_closedBall.mp (hr (subset_tsupport _ hx))
    have hxb : x ∈ closedBall 0 b.rIn := mem_closedBall.mpr
      (hxr.trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one)))
    rw [b.one_of_mem_closedBall hxb, mul_one, ← Real.norm_eq_abs]
    exact hC x
  · intro v hv x
    change C * b (x - v) ≤ C * d x
    apply mul_le_mul_of_nonneg_left _ hc
    by_cases hx : R + 1 ≤ dist (x - v) 0
    · rw [b.zero_of_le_dist hx]
      exact d.nonneg
    have hxd : x ∈ closedBall 0 d.rIn := by
      apply mem_closedBall.mpr
      change dist x 0 ≤ R + 2
      rw [dist_zero_right, ← dist_eq_norm] at hx
      linarith only [hx, hv, dist_triangle x v 0]
    rw [d.one_of_mem_closedBall hxd]
    exact b.le_one

theorem exists_restriction (b : ContDiffBump (0 : ℝ)) (F : RealTest)
    (hf : HasCompactSupport ⇑F) :
    ∃ g : RealTest, ∀ x, g x = b (x 0) * F x := by
  have hc : HasCompactSupport (fun x => b (x 0) * F x) := hf.mul_left
  exact ⟨hc.toSchwartzMap ((b.contDiff.comp (contDiff_apply ℝ _ _)).mul (F.smooth _)),
    fun _ => rfl⟩

theorem exists_trim (b : ContDiffBump (0 : ℝ)) (f : RealTest)
    (hf : HasCompactSupport ⇑f) :
    ∃ g : RealTest, HasCompactSupport ⇑g ∧ tsupport ⇑g ⊆ tsupport ⇑f ∧
      (∀ x ∈ tsupport ⇑g, b.rIn ≤ |x 0|) ∧ ∀ x, |(g - f) x| = b (x 0) * |f x| := by
  let u (x : Point 2) := (1 - b (x 0)) * f x
  have hc : HasCompactSupport u := hf.mul_left
  refine ⟨hc.toSchwartzMap
    ((contDiff_const.sub (b.contDiff.comp (contDiff_apply ℝ _ _))).mul (f.smooth _)),
    hc, tsupport_mul_subset_right, ?_, ?_⟩
  · have hs : tsupport u ⊆ {x | b.rIn ≤ dist (x 0) 0} := by
      apply closure_minimal _ (isClosed_le continuous_const
        ((continuous_apply 0).dist continuous_const))
      intro x hx
      change b.rIn ≤ dist (x 0) 0
      by_contra! h
      exact hx (by simp [u, b.one_of_mem_closedBall (mem_closedBall.mpr h.le)])
    intro x hx
    have he : b.rIn ≤ dist (x 0) 0 := hs hx
    simpa only [Real.dist_eq, sub_zero] using he
  · intro x
    change |(1 - b (x 0)) * f x - f x| = _
    rw [sub_mul, one_mul, sub_right_comm, sub_self, zero_sub, abs_neg, abs_mul,
      abs_of_nonneg b.nonneg]

end UniqueCFT.PlaneRemoval
end
