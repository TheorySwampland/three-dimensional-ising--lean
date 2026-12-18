module

public import StressTensor.Ward.Domination
public import StressTensor.Ward.Test
import UniqueCFT.Field.GNS.Derivative

/-! Central spin differences transport a magnetic test by the negative
divergence. The strong Schwartz derivative of translations and a common
compact envelope allow the moving test to pass through all mixed moments. -/

@[expose] public section
noncomputable section
namespace StressTensor.Ward

open Filter MeasureTheory Metric QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {μ : FieldLaw} {ν : CriticalState} {z : ℝ → NormalizationFactor} {m : ℕ}
    {f : Fin m → RealTest}

/-- A single moving Schwartz test with common compact support. -/
theorem moving_compact (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hf : IsCompactFamily f) (i : Fin m) {F : ℝ → RealTest} {u : RealTest}
    (ht : Tendsto F (𝓝[>] 0) (𝓝 u)) {K : Set (Point 2)} (hK : IsCompact K)
    (he : ∀ᶠ a in 𝓝[>] (0 : ℝ), ∀ x ∉ K, F a x = u x) :
    Tendsto (fun a => mixedMoment (rescaledFieldLaw ν a (z a)) (Function.update f i (F a)))
      (𝓝[>] 0) (𝓝 (mixedMoment μ (Function.update f i u))) := by
  let q : Seminorm ℝ RealTest := SchwartzMap.seminorm ℝ 0 0
  have hq : Continuous q :=
    (schwartz_withSeminorms ℝ (Point 2) ℝ).continuous_seminorm (0,0)
  have hd : Tendsto (fun a => q (F a - u)) (𝓝[>] 0) (𝓝 0) := by
    simpa only [Function.comp_def, sub_self, map_zero] using
      (hq.tendsto _).comp (ht.sub_const u)
  obtain ⟨r, hr⟩ := hK.isBounded.subset_closedBall 0
  let R := |r| + 1
  let b : ContDiffBump (0 : Point 2) :=
    ⟨R, R + 1, by unfold R; positivity, lt_add_one R⟩
  let χ : RealTest := b.hasCompactSupport.toSchwartzMap b.contDiff
  apply tendsto_moving_moment hl hf i hd χ
  filter_upwards [he] with a ha
  intro x
  change |F a x - u x| ≤ q (F a - u) * b x
  by_cases hx : x ∈ K
  · have hb : b x = 1 := b.one_of_mem_closedBall (mem_closedBall.mpr
      ((mem_closedBall.mp (hr hx)).trans ((le_abs_self r).trans (le_add_of_nonneg_right zero_le_one))))
    rw [hb, mul_one, ← Real.norm_eq_abs]
    exact SchwartzMap.norm_le_seminorm ℝ (F a - u) x
  rw [ha x hx, sub_self, abs_zero]
  exact mul_nonneg (apply_nonneg _ _) b.nonneg

/-- Secant quotient for a translation on the magnetic test, transposed
from translation of the insertion. -/
def quotient (a : ℝ) (i : Fin 3) (g : RealTest) : RealTest :=
  a⁻¹ • (g.compSubConstCLM ℝ (a • Pi.single i 1) - g)

def central (a : ℝ) (i : Fin 3) (g : RealTest) : RealTest :=
  (1 / 2 : ℝ) • (quotient a i g + quotient (-a) i g)

theorem quotient_tendsto (i : Fin 3) (g : RealTest) :
    Tendsto (fun a => quotient a i g) (𝓝[≠] 0) (𝓝 (-partialTest i g)) := by
  have h : GNS.testDerivative (Pi.single i 1) g = -partialTest i g := by
    ext x
    rw [GNS.testDerivative_apply, neg_apply, partial_apply]
  rw [← h]
  exact GNS.tendsto_shift_quotient _ _

theorem central_tendsto (i : Fin 3) (g : RealTest) :
    Tendsto (fun a => central a i g) (𝓝[>] 0) (𝓝 (-partialTest i g)) := by
  have hp : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝[≠] 0) :=
    nhdsWithin_mono _ (fun _ ha => ne_of_gt ha)
  have hn : Tendsto (fun a : ℝ => -a) (𝓝[>] 0) (𝓝[≠] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
    · simpa only [neg_zero, id_eq] using
        (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds).neg
    · filter_upwards [self_mem_nhdsWithin] with a ha
      exact neg_ne_zero.mpr (ne_of_gt ha)
  have ht := (quotient_tendsto i g).comp hp
  have ht' := (quotient_tendsto i g).comp hn
  have hs := (ht.add ht').const_smul (1 / 2 : ℝ)
  rw [← two_smul ℝ, smul_smul, one_div, inv_mul_cancel₀ (by norm_num : (2 : ℝ) ≠ 0), one_smul] at hs
  simpa only [central, one_div, Function.comp_apply, id_eq] using hs

theorem central_apply (a : ℝ) (i : Fin 3) (g : RealTest) (x : Point 2) :
    central a i g x =
      (g (x - a • Pi.single i 1) - g (x + a • Pi.single i 1)) / (2 * a) := by
  simp only [central, quotient, smul_apply, smul_eq_mul, add_apply, sub_apply,
    SchwartzMap.compSubConstCLM_apply, neg_smul, neg_apply, sub_neg_eq_add, inv_neg]
  ring

theorem central_support (a : ℝ) (ha : |a| ≤ 1) (i : Fin 3) (g : RealTest)
    {r : ℝ} (hr : tsupport (g : Point 2 → ℝ) ⊆ closedBall 0 r) (x : Point 2)
    (hx : x ∉ closedBall 0 (r + 1)) :
    central a i g x = -partialTest i g x := by
  have hfar (v : Point 2) (hv : ‖v‖ ≤ 1) : x - v ∉ tsupport (g : Point 2 → ℝ) := by
    intro hv'
    apply hx
    rw [mem_closedBall, dist_zero_right, ← sub_add_cancel x v]
    exact (norm_add_le _ _).trans
      (add_le_add (by simpa only [dist_zero_right] using mem_closedBall.mp (hr hv')) hv)
  have hu : ‖a • (Pi.single i 1 : Point 2)‖ ≤ 1 := by
    simpa only [norm_smul, Real.norm_eq_abs, Pi.norm_single, norm_one, mul_one] using ha
  have h₀ : x ∉ tsupport (g : Point 2 → ℝ) := by
    simpa only [sub_zero] using hfar 0 (by simp)
  have h₁ := hfar _ hu
  have h₂ : x + a • Pi.single i 1 ∉ tsupport (g : Point 2 → ℝ) := by
    simpa only [sub_neg_eq_add] using hfar (-(a • Pi.single i 1)) (by rwa [norm_neg])
  rw [central_apply, partial_apply, image_eq_zero_of_notMem_tsupport h₁,
    image_eq_zero_of_notMem_tsupport h₂, fderiv_of_notMem_tsupport ℝ h₀]
  simp

theorem central_moment (hl : IsFieldLimit ν (𝓝[>] 0) id z μ)
    (hf : IsCompactFamily f) (i : Fin m) (d : Fin 3) {g : RealTest}
    (hg : HasCompactSupport (g : Point 2 → ℝ)) :
    Tendsto (fun a => mixedMoment (rescaledFieldLaw ν a (z a))
      (Function.update f i (central a d g))) (𝓝[>] 0)
      (𝓝 (mixedMoment μ (Function.update f i (-partialTest d g)))) := by
  obtain ⟨r, hr⟩ := hg.isCompact.isBounded.subset_closedBall 0
  apply moving_compact hl hf i (central_tendsto d g) (isCompact_closedBall 0 (r + 1))
  filter_upwards [self_mem_nhdsWithin,
    (show Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) from nhdsWithin_le_nhds).eventually_le_const
      zero_lt_one] with a ha ha'
  exact fun x hx => central_support a (by rwa [abs_of_pos ha]) d g hr x hx

end StressTensor.Ward
end
