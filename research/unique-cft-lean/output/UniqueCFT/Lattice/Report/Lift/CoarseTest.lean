module

public import UniqueCFT.Lattice.Report.Lift.Encoded
public import UniqueCFT.Lattice.Report.Lift.Width
public import UniqueCFT.Lattice.Report.Lift.Test
import IsingI.Compose
import Mathlib.Tactic.Linarith

/-! A bounded continuous test of the coarse magnetization can be
pulled back to the fine field with the limiting change of units.
The error from using the actual lattice normalization tends to zero
also in the presence of any finite letter likelihood. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open Filter MeasureTheory QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Classical Topology BoundedContinuousFunction

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {s : ℕ → ℕ} {W : ∀ j, Allowed P (s j)} {μ : FieldLaw} {K : Kernel P.menu.A}
    {n : ℕ} {Δ : ℝ}

def shrink (n : ℕ) (hn : 0 < n) (Δ : ℝ) (X : TemperedField) : TemperedField :=
  ((n:ℝ)^(3-Δ))⁻¹ • X.comp (dilateTest (n:ℝ)⁻¹ (inv_pos.mpr (Nat.cast_pos.mpr hn)))

theorem shrink_continuous (n : ℕ) (hn : 0 < n) (Δ : ℝ) : Continuous (shrink n hn Δ) :=
  (continuous_const_smul _).comp (IsingI.continuous_comp_right _)

theorem shrink_fine (n : ℕ) (hn : 0 < n) (Δ : ℝ) (X : TemperedField) :
    shrink n hn Δ (fine n hn Δ X) = X := by
  have hp : (0:ℝ) < n := Nat.cast_pos.mpr hn
  ext f
  rw [shrink,smul_apply,ContinuousLinearMap.comp_apply,fine,smul_apply,
    ContinuousLinearMap.comp_apply,inv_smul_smul₀ (Real.rpow_pos_of_pos hp _).ne']
  apply congrArg X
  apply SchwartzMap.ext
  intro z
  change f ((n:ℝ)⁻¹ • ((n:ℝ) • z)) = f z
  rw [inv_smul_smul₀ hp.ne']

def pull (n : ℕ) (hn : 0 < n) (Δ : ℝ) (F : TemperedField →ᵇ ℝ) : TemperedField →ᵇ ℝ :=
  BoundedContinuousFunction.ofNormedAddCommGroup
    (fun X => F (shrink n hn Δ X)) (F.continuous.comp (shrink_continuous _ _ _))
    ‖F‖ (fun _ => F.norm_coe_le_norm _)

theorem pull_fine (n : ℕ) (hn : 0 < n) (Δ : ℝ) (F : TemperedField →ᵇ ℝ) (X : TemperedField) :
    pull n hn Δ F (fine n hn Δ X) = F X := by
  change F (shrink n hn Δ (fine n hn Δ X)) = F X
  rw [shrink_fine]

theorem Width.pull_gap (w : Width ν p μ s) (hs : IsScaleCovariant μ Δ)
    (hn : 0 < n) (F : TemperedField →ᵇ ℝ) :
    Tendsto (fun j => ∫ σ, |F (lattice ν p (s j*n) σ) -
      pull n hn Δ F (lattice ν p (s j) σ)| ∂ν.val.toMeasure) atTop (𝓝 0) := by
  let G := pull n hn Δ F
  let T := fun X c => |F X - G (enlarge n hn c X)|
  have hc : Continuous (Function.uncurry T) :=
    ((F.continuous.comp continuous_fst).sub (G.continuous.comp (enlarge_continuous _ _))).abs
  have hb (X c) : |T X c| ≤ ‖F‖+‖G‖ := by
    unfold T
    rw [abs_abs]
    exact (abs_sub _ _).trans (add_le_add
      ((Real.norm_eq_abs _).symm.trans_le (F.norm_coe_le_norm _))
      ((Real.norm_eq_abs _).symm.trans_le (G.norm_coe_le_norm _)))
  have ht := tendsto_integral_joint (w.next hs hn).field (w.change_limit hs hn) hc hb
  have hz (X) : T X ((n:ℝ)^(3-Δ)) = 0 := by
    change |F X - pull n hn Δ F (fine n hn Δ X)| = 0
    rw [pull_fine,sub_self,abs_zero]
  simp only [hz,integral_zero] at ht
  apply ht.congr'
  filter_upwards [w.enlarge_lattice hs hn] with j hj
  exact integral_congr_ae (.of_forall fun σ => by
    change |F (lattice ν p (s j*n) σ) - G (enlarge n hn (change ν p n (s j))
      (lattice ν p (s j*n) σ))| = _
    rw [hj])

theorem weighted_spin {q d : ℕ} (V : Allowed P q) (hd : 0 < d) (S : Finset Site)
    (x : Site → P.menu.A) (F : TemperedField →ᵇ ℝ) :
    Integrable (fun σ => F (lattice ν p d σ) * Instrument.likelihood V.copies S x σ)
      ν.val.toMeasure := by
  have hL := (Instrument.likelihood_local V.copies S x).integrable ν.val
  apply (hL.const_mul ‖F‖).mono'
    ((F.continuous.comp (lattice_continuous ν p hd)).aestronglyMeasurable.mul
      hL.aestronglyMeasurable)
  filter_upwards with σ
  rw [Pi.mul_apply,norm_mul,Real.norm_of_nonneg (Instrument.likelihood_positive _ _ _ _).le]
  exact mul_le_mul_of_nonneg_right (F.norm_coe_le_norm _) (Instrument.likelihood_positive _ _ _ _).le

theorem Mixed.record_integrable (h : Mixed s W μ K) (S : Finset Site) (x : Site → P.menu.A) :
    Integrable (record K S x) μ.toMeasure := by
  by_contra hn
  exact ((pow_pos (half_pos P.menu.pos) _).trans_le (h.mass_lower S x)).ne' (integral_undef hn)

theorem Mixed.coarse_test (h : Mixed s W μ K) (w : Width ν p μ s)
    (hs : IsScaleCovariant μ Δ) (hn : 0 < n) (S : Finset Site) (x : Site → P.menu.A)
    (F : TemperedField →ᵇ ℝ) :
    Tendsto (fun j => ∫ σ, F (lattice ν p (s j*n) σ) *
      Instrument.likelihood (W j).copies S x σ ∂ν.val.toMeasure) atTop
      (𝓝 (∫ X, F X * record K S x (fine n hn Δ X) ∂μ.toMeasure)) := by
  let G := pull n hn Δ F
  have he : (∫ X, F X * record K S x (fine n hn Δ X) ∂μ.toMeasure) =
      ∫ X, G X * record K S x X ∂μ.toMeasure := by
    have hp := fine_preserving hs hn
    have hm := G.continuous.aestronglyMeasurable.mul (h.record_integrable S x).aestronglyMeasurable
    have hh := integral_map hp.measurable.aemeasurable (by rw [hp.map_eq]; exact hm)
    rw [hp.map_eq] at hh
    refine Eq.trans ?_ hh.symm
    exact integral_congr_ae (.of_forall fun X =>
      congrArg (fun c => c * record K S x (fine n hn Δ X)) (pull_fine n hn Δ F X).symm)
  rw [he]
  have ht := h S x G
  refine Metric.tendsto_nhds.mpr fun ε hε => ?_
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/2) (half_pos hε),
    (w.pull_gap hs hn F).eventually_lt_const (half_pos hε)] with j hj hv
  apply (dist_triangle _ (∫ σ, G (lattice ν p (s j) σ) *
    Instrument.likelihood (W j).copies S x σ ∂ν.val.toMeasure) _).trans_lt
  refine (add_lt_add ?_ hj).trans_eq (add_halves ε)
  have hp := (w.next hs hn).pos j
  have hi := ((F.continuous.comp (lattice_continuous ν p hp)).sub
    (G.continuous.comp (lattice_continuous ν p (w.pos j)))).abs.integrable_of_hasCompactSupport
      (μ := ν.val.toMeasure) (.of_compactSpace _)
  rw [Real.dist_eq,← integral_sub (weighted_spin (W j) hp S x F)
    (weighted_spin (W j) (w.pos j) S x G)]
  refine abs_integral_le_integral_abs.trans_lt ((integral_mono_of_nonneg
    (.of_forall fun _ => abs_nonneg _) hi ?_).trans_lt hv)
  filter_upwards with σ
  rw [← sub_mul,abs_mul,abs_of_pos (Instrument.likelihood_positive _ _ _ _)]
  exact mul_le_of_le_one_right (abs_nonneg _)
    (Finset.prod_le_one₀ (fun _ _ => (Law.positive _ _).le) (fun _ _ => Law.le_one _ _))

end UniqueCFT.Report.Lift
end
