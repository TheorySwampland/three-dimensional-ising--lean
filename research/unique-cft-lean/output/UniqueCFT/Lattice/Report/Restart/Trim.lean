module

public import UniqueCFT.Lattice.Report.Restart.Rational
public import UniqueCFT.Lattice.Report.Restart.Compose
import Mathlib.Tactic.Linarith
import NonzeroQFT.Magnetization

/-! Rational preprocessing of only the auxiliary screening readings.
The analytic rule, symmetry, lower probability and strict support
are retained on every field. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Restart

open QFTModel.Ising3D Response
open scoped Classical

variable {A : Type} [Fintype A] {φ : A → A} {r m a : ℝ}

theorem regular_trim {I : Type} [Fintype I] {F : (I → ℝ) → ℝ}
    (h : RegularScalar F) (ha : 0 < a) :
    RegularScalar (fun z : I → ℝ => F (fun i => trim a (z i))) := by
  obtain ⟨⟨C,hC⟩,hf⟩ := h
  constructor
  · refine ⟨C,LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    apply (hC.dist_le_mul _ _).trans
    apply mul_le_mul_of_nonneg_left _ C.coe_nonneg
    apply (dist_pi_le_iff dist_nonneg).mpr
    intro i
    rw [Real.dist_eq]
    exact (trim_change ha _ _).trans ((Real.dist_eq _ _).symm.trans_le (dist_le_pi_dist _ _ i))
  intro z
  apply (hf _).fun_comp
  apply analyticAt_pi_iff.mpr
  intro i
  have hi : AnalyticAt ℝ (fun y : I → ℝ => y i) z :=
    (ContinuousLinearMap.proj i : (I → ℝ) →L[ℝ] ℝ).analyticAt _
  exact hi.div ((analyticAt_const (v := (1:ℝ))).add ((analyticAt_const (v := a)).mul hi |>.pow 2))
    (by change (1:ℝ) + (a*z i)^2 ≠ 0; positivity)

def pre (F : Formula φ r m) (a : ℝ) (X : TemperedField) :=
  F.law (fun j => trim a (X (F.test j)))

theorem pre_continuous (F : Formula φ r m) (b : A) :
    Continuous (fun z : TemperedField × ℝ => (pre F z.2 z.1).mass b) := by
  apply (F.regular b).continuous.comp
  apply continuous_pi
  intro j
  have he := (continuous_eval_const (F.test j) : Continuous (fun X : TemperedField => X (F.test j)))
  exact (he.comp continuous_fst).div (continuous_const.add
    ((continuous_snd.mul (he.comp continuous_fst)).pow 2)) fun x => by
      change (1:ℝ) + (x.2 * x.1 (F.test j))^2 ≠ 0
      positivity

def preprocess (F : Formula φ r m) (a : ℝ) : Sensor A where
  read := pre F a
  continuous b := (pre_continuous F b).comp (continuous_id.prodMk continuous_const)

theorem preprocess_regular (F : Formula φ r m) (ha : 0 < a) :
    (preprocess F a).Regular r m :=
  ⟨F.I,F.index,F.test,(fun z => F.law (fun j => trim a (z j))),F.interior,
    fun b => regular_trim (F.regular b) ha,fun _ b => F.lower _ b,fun _ => rfl⟩

theorem preprocess_flip (F : Formula φ r m) (a : ℝ) (X : TemperedField) (b : A) :
    ((preprocess F a).read (-X)).mass (φ b) = ((preprocess F a).read X).mass b := by
  simp only [preprocess,pre,neg_apply,trim_neg]
  exact F.symmetric _ _

theorem preprocess_tame (F : Formula φ r m) (ha : 0 < a) : TameSensor (preprocess F a) := by
  intro b
  exact curve_compose (fun X j => trim a (X (F.test j))) (fun j => trim_curve ha _)
    (inv_pos.mpr ha).le (fun _ _ => trim_bound ha _) (F.regular b).2

theorem preprocess_supported (F : Formula φ r m) (δ : ℝ)
    (ν : CriticalState) (p : NormalizationTest) (hr : 0 < r) (ha : 0 < a) :
    (preprocess F δ).Supported ν p a (Annulus.core r a) := by
  intro σ τ he
  apply congrArg F.law
  funext j
  apply congrArg (trim δ)
  let f := F.test j
  have hm : ∀ x ∉ Annulus.core r a, f (latticePoint a x) = 0 := by
    intro x hx
    apply image_eq_zero_of_notMem_tsupport
    intro h
    apply hx
    rw [Annulus.mem_core_iff ha hr]
    simpa only [dist_zero_right] using (Metric.mem_ball.mp ((F.interior j).2 h)).le
  change (normalization ν p a)⁻¹ * rawMagnetization a σ f =
    (normalization ν p a)⁻¹ * rawMagnetization a τ f
  have hraw (ρ : SpinConfiguration) : rawMagnetization a ρ f =
      ∑' x, a ^ 3 * spinValue ρ x * f (latticePoint a x) :=
    ConstructiveQFT.Model.Ising3D.ScalingLimit.rawMagnetization_apply_eq_tsum ha ρ f
  rw [hraw,hraw]
  apply congrArg ((normalization ν p a)⁻¹ * ·)
  apply tsum_congr
  intro x
  by_cases hx : x ∈ Annulus.core r a
  · simp only [spinValue,he x hx]
  simp only [hm x hx,mul_zero]

end UniqueCFT.Report.Restart
end
