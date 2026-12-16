module

public import UniqueCFT.Lattice.Report.Lift.Sound
public import UniqueCFT.Lattice.Report.Lift.Completion
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Linarith

/-! Closure of the simultaneous mark and coordinate estimates in the
almost everywhere topology of full-support kernels. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open MeasureTheory Filter QFTModel.Ising3D
open scoped Topology Classical

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {i : P.menu.I} {μ : FieldLaw} {K H : Kernel P.menu.A} {r R d : ℝ}

theorem Local.integrable {A : Type} [Fintype A] {F : Kernel A} (h : Local F r)
    (μ : FieldLaw) (b : A) : Integrable (fun X => (F X).mass b) μ.toMeasure :=
  (integrable_const (1 : ℝ)).mono' (h.measurable b).aestronglyMeasurable
    (.of_forall fun X => by
      rw [Real.norm_eq_abs,abs_of_pos ((F X).positive b)]
      exact (F X).le_one b)

theorem Local.integrable_sq {A : Type} [Fintype A] {F G : Kernel A} (h : Local F r)
    (h' : Local G R) (μ : FieldLaw) (b : A) :
    Integrable (fun X => ((F X).mass b - (G X).mass b)^2) μ.toMeasure := by
  refine (integrable_const (2^2 : ℝ)).mono'
    (((h.measurable b).sub (h'.measurable b)).pow_const (2:ℕ)).aestronglyMeasurable
    (.of_forall fun X => ?_)
  rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
  refine pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans ?_) 2
  rw [abs_of_pos ((F X).positive b),abs_of_pos ((G X).positive b)]
  exact (add_le_add ((F X).le_one b) ((G X).le_one b)).trans_eq (by norm_num)

theorem Within.absolute (h : Within P μ K H d) (hk : Local K r) (hh : Local H R)
    (hd : 0 < d) (b : P.menu.A) :
    (∫ X, |(K X).mass b - (H X).mass b| ∂μ.toMeasure) ≤ d := by
  have hx : (∫ X, (2*d)*|(K X).mass b - (H X).mass b| ∂μ.toMeasure) ≤
      ∫ X, ((K X).mass b - (H X).mass b)^2 + d^2 ∂μ.toMeasure := by
    refine integral_mono_of_nonneg (.of_forall fun X => mul_nonneg (by positivity)
      (abs_nonneg _)) ((hk.integrable_sq hh μ b).add (integrable_const _))
        (.of_forall fun X => ?_)
    dsimp
    nlinarith only [sq_nonneg (|(K X).mass b - (H X).mass b| - d),
      sq_abs ((K X).mass b - (H X).mass b)]
  rw [integral_const_mul,integral_add (hk.integrable_sq hh μ b) (integrable_const _),
    integral_const,probReal_univ,one_smul] at hx
  apply le_of_mul_le_mul_left _ (show 0 < 2*d by positivity)
  nlinarith only [hx,h.mass b]

theorem Within.equal (h : Within P μ K H 0) (hk : Local K r) (hh : Local H R) :
    K =ᵐ[μ.toMeasure] H := by
  have he : ∀ᵐ X ∂μ.toMeasure, ∀ b, (K X).mass b = (H X).mass b := by
    rw [ae_all_iff]
    intro b
    have hi := h.mass b
    rw [zero_pow (by decide : (2:ℕ) ≠ 0)] at hi
    have hz := (integral_eq_zero_iff_of_nonneg (fun _ => sq_nonneg _)
      (hk.integrable_sq hh μ b)).mp (le_antisymm hi (integral_nonneg fun _ => sq_nonneg _))
    filter_upwards [hz] with X hx
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hx)
  exact he.mono fun X hx => Law.ext (funext hx)

variable {F G : ℕ → Kernel P.menu.A} {u : ℕ → ℝ}

theorem Within.limit (h : ∀ j, Within P μ (F j) (G j) (u j)) (hu : Tendsto u atTop (𝓝 d))
    (hf : ∀ j, Local (F j) r) (hg : ∀ j, Local (G j) R)
    (hk : ∀ᵐ X ∂μ.toMeasure, ∀ b, Tendsto (fun j => (F j X).mass b) atTop (𝓝 ((K X).mass b)))
    (hh : ∀ᵐ X ∂μ.toMeasure, ∀ b, Tendsto (fun j => (G j X).mass b) atTop (𝓝 ((H X).mass b))) :
    Within P μ K H d := by
  have aux (f g : ℕ → TemperedField → ℝ) (k l : TemperedField → ℝ)
      (hm : ∀ j, Measurable (f j)) (hn : ∀ j, Measurable (g j))
      (hb : ∀ j X, |f j X| ≤ 1) (hc : ∀ j X, |g j X| ≤ 1)
      (ht : ∀ᵐ X ∂μ.toMeasure, Tendsto (fun j => f j X) atTop (𝓝 (k X)))
      (hd : ∀ᵐ X ∂μ.toMeasure, Tendsto (fun j => g j X) atTop (𝓝 (l X)))
      (he : ∀ j, (∫ X, (f j X-g j X)^2 ∂μ.toMeasure) ≤ u j ^ 2) :
      (∫ X, (k X-l X)^2 ∂μ.toMeasure) ≤ d^2 := by
    apply le_of_tendsto_of_tendsto _ (hu.pow 2) (.of_forall he)
    refine tendsto_integral_of_dominated_convergence (fun _ => 2^2)
      (fun j => (((hm j).sub (hn j)).pow_const (2:ℕ)).aestronglyMeasurable)
      (integrable_const _) (fun j => .of_forall fun X => ?_) ?_
    · rw [Real.norm_eq_abs,abs_of_nonneg (sq_nonneg _),← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) ((abs_sub _ _).trans
        ((add_le_add (hb j X) (hc j X)).trans_eq (by norm_num))) _
    filter_upwards [ht,hd] with X hx hy
    exact (hx.sub hy).pow _
  constructor
  · apply aux (fun j X => (F j X).mean P.menu.mark)
      (fun j X => (G j X).mean P.menu.mark) _ _
      (fun j => Finset.measurable_sum _ fun b _ =>
        ((hf j).measurable b).mul measurable_const)
      (fun j => Finset.measurable_sum _ fun b _ =>
        ((hg j).measurable b).mul measurable_const)
      (fun j X => (F j X).abs_mean_bound fun b => (P.menu.unit b).le)
      (fun j X => (G j X).abs_mean_bound fun b => (P.menu.unit b).le)
      _ _ (fun j => (h j).mark)
    · exact hk.mono fun _ hx => tendsto_finsetSum _ fun b _ => (hx b).mul_const _
    exact hh.mono fun _ hx => tendsto_finsetSum _ fun b _ => (hx b).mul_const _
  intro b
  exact aux (fun j X => (F j X).mass b) (fun j X => (G j X).mass b) _ _
    (fun j => (hf j).measurable b) (fun j => (hg j).measurable b)
    (fun j X => (abs_of_pos ((F j X).positive b)).trans_le ((F j X).le_one b))
    (fun j X => (abs_of_pos ((G j X).positive b)).trans_le ((G j X).le_one b))
    (hk.mono fun _ hx => hx b) (hh.mono fun _ hx => hx b) (fun j => (h j).mass b)

end UniqueCFT.Report.Lift
end
