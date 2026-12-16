module

public import UniqueCFT.Conformal.Strict.Lift
public import UniqueCFT.Analysis.Modular.Logarithm.Polar
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-! Equality of finite logarithmic forms for nested algebras forces
equality of their polar vectors in a common representation. The
support corners themselves need not be nested. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Corner

open UniqueCFT.Modular UniqueCFT.Modular.Logarithm Filter MeasureTheory Set ClosedSubmodule
open scoped InnerProductSpace Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {M N : VonNeumannAlgebra H} {Ω : H} (a : Corner M Ω) (b : Corner N Ω)

private abbrev space := standard a.cyclic a.dual

private def fst (x : a.K) (t : ℝ) := transform a.space (resolver a.space t x)
private def snd (x : a.K) (t : ℝ) := flip a.space (resolver a.space t x)

private theorem sub_sq (X : H →L[ℂ] H) (x : a.K) :
    ‖a.compress X a.point - x‖ ^ 2 - ‖a.compress X a.point‖ ^ 2 =
      ‖X Ω - x.val‖ ^ 2 - ‖X Ω‖ ^ 2 := by
  rw [norm_sub_sq (𝕜 := ℂ), norm_sub_sq (𝕜 := ℂ), ← inner_conj_symm (a.compress X a.point),
    ← inner_conj_symm (X Ω), a.inner_compress]
  change ‖a.compress X a.point‖ ^ 2 - _ + ‖x.val‖ ^ 2 - _ = _
  ring

private theorem ambient_score (x : a.K) {t : ℝ} (ht : 0 < t) (X : H →L[ℂ] H) (hX : X ∈ M) :
    2 * (⟪x.val,X Ω⟫_ℂ).re - (t * ‖X Ω‖ ^ 2 + ‖star X Ω‖ ^ 2) =
      resValue a.space x t -
        (t * ‖X Ω - (a.fst x t).val‖ ^ 2 + ‖star X Ω - (a.snd x t).val‖ ^ 2) := by
  have he := resolver_score a.space x ht _ _ (local_graph a.cyclic a.dual (a.mem hX))
  change 2 * (⟪x, a.compress X a.point⟫_ℂ).re -
    (t * ‖a.compress X a.point‖ ^ 2 + ‖star (a.compress X) a.point‖ ^ 2) =
    resValue a.space x t - (t * ‖a.compress X a.point - a.fst x t‖ ^ 2 +
      ‖star (a.compress X) a.point - a.snd x t‖ ^ 2) at he
  rw [a.inner_compress, a.star_compress] at he
  change 2 * (⟪x.val, X Ω⟫_ℂ).re - _ = _ at he
  linear_combination he - t * a.sub_sq X (a.fst x t) - a.sub_sq (star X) (a.snd x t)

private theorem res_deficit (h : M ≤ N) (x : a.K) (y : b.K) (hx : x.val = y.val)
    {t : ℝ} (ht : 0 < t) :
    resValue a.space x t = resValue b.space y t -
      (t * ‖(a.fst x t).val - (b.fst y t).val‖ ^ 2 +
        ‖(a.snd x t).val - (b.snd y t).val‖ ^ 2) := by
  let D := {p : H × H |
    2 * (⟪y.val,p.1⟫_ℂ).re - (t * ‖p.1‖ ^ 2 + ‖p.2‖ ^ 2) =
      resValue b.space y t -
        (t * ‖p.1 - (b.fst y t).val‖ ^ 2 + ‖p.2 - (b.snd y t).val‖ ^ 2)}
  have hd : IsClosed D := isClosed_eq (by fun_prop) (by fun_prop)
  have hg : Graph a.space (a.fst x t) (a.snd x t) := transform_graph _ _
  have he := a.graph_lift hg hd (fun X hX => b.ambient_score y ht X (h hX))
  have hs := resolver_score a.space x ht _ _ hg
  change 2 * (⟪x,a.fst x t⟫_ℂ).re - (t * ‖a.fst x t‖ ^ 2 + ‖a.snd x t‖ ^ 2) =
    resValue a.space x t - (t * ‖a.fst x t - a.fst x t‖ ^ 2 +
      ‖a.snd x t - a.snd x t‖ ^ 2) at hs
  simp only [sub_self, norm_zero, zero_pow two_ne_zero, mul_zero, add_zero, sub_zero] at hs
  rw [← hs]
  change 2 * (⟪x.val,(a.fst x t).val⟫_ℂ).re - _ = _
  rw [hx]
  exact he

private theorem frequent_one {P : ℝ → Prop}
    (h : ∀ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), P t) : ∃ᶠ t in 𝓝[>] 1, P t := by
  intro hn
  obtain ⟨b,hb,he⟩ := mem_nhdsGT_iff_exists_Ioo_subset.mp hn
  have ha : ∃ᵐ t ∂volume.restrict (Ioi (0 : ℝ)), t ∈ Ioo 1 b := by
    rw [frequently_ae_mem_iff, Measure.restrict_apply measurableSet_Ioo,
      inter_eq_left.mpr (show Ioo (1 : ℝ) b ⊆ Ioi (0 : ℝ) from
        fun _ ht => lt_trans zero_lt_one ht.1), Real.volume_Ioo]
    exact (ENNReal.ofReal_pos.mpr (sub_pos.mpr hb)).ne'
  obtain ⟨t,ht,hp⟩ := (ha.and_eventually h).exists
  exact he ht hp

/-- Strictness of the integrated resolvent under inclusion, expressed
as an equality of canonical polar vectors. -/
theorem polar_eq_of_entropy_eq (h : M ≤ N) (x : a.K) (y : b.K) (hx : x.val = y.val)
    (hi : IntegrableOn (gap (standard a.cyclic a.dual) x) (Ioi 0))
    (hj : IntegrableOn (gap (standard b.cyclic b.dual) y) (Ioi 0))
    (he : entropy (standard a.cyclic a.dual) x = entropy (standard b.cyclic b.dual) y) :
    (polar (standard a.cyclic a.dual) x).val = (polar (standard b.cyclic b.dual) y).val := by
  have hn : ‖x‖ = ‖y‖ := congrArg norm hx
  have hle : gap a.space x ≤ᵐ[volume.restrict (Ioi (0 : ℝ))] gap b.space y := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    change 0 < t at ht
    rw [gap, gap, hn, a.res_deficit b h x y hx ht]
    exact sub_le_sub (sub_le_self _ (add_nonneg (mul_nonneg (le_of_lt ht)
      (sq_nonneg _)) (sq_nonneg _))) le_rfl
  have hh := (integral_eq_iff_of_ae_le hi hj hle).mp he
  refine polar_eq_of_frequently_resolver
    (S := a.space) (T := b.space) (x := x) (y := y)
    (i := a.K.toSubmodule.subtypeL.restrictScalars ℝ)
    (j := b.K.toSubmodule.subtypeL.restrictScalars ℝ) (frequent_one ?_)
  filter_upwards [ae_restrict_mem measurableSet_Ioi, hh] with t ht hh'
  change 0 < t at ht
  change gap a.space x t = gap b.space y t at hh'
  rw [gap, gap, hn, a.res_deficit b h x y hx ht] at hh'
  have hv := congrArg (fun v => v + ‖y‖ ^ 2 / (1 + t)) hh'
  simp only [sub_add_cancel] at hv
  have hz := sub_eq_self.mp hv
  exact sub_eq_zero.mp (norm_eq_zero.mp
    (sq_eq_zero_iff.mp ((add_eq_zero_iff_of_nonneg
      (mul_nonneg (le_of_lt ht) (sq_nonneg _)) (sq_nonneg _)).mp hz).2))

end UniqueCFT.Entropy.PulseWord.Algebra.FiniteChain.Corner
end
