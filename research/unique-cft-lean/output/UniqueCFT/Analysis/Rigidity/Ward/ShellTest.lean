module

public import UniqueCFT.Analysis.Rigidity.Ward.RegulatedFlux
import Mathlib.Analysis.Normed.Group.Bounded
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A single class of annular weights covers finite cutoff differences
and the infinitesimal normal with any continuous velocity factor. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Ward

open Set Metric MeasureTheory

structure ShellTest (w : Position → ℝ) : Prop where
  continuous : Continuous w
  compact : HasCompactSupport w
  away : 0 ∉ tsupport w

namespace ShellTest

variable {w χ : Position → ℝ} {R r : ℝ}

theorem of_band (hw : Continuous w) (hr : 0 < r)
    (h : ∀ z, w z ≠ 0 → ‖z‖ ∈ Icc r R) : ShellTest w := by
  have hs : Function.support w ⊆ {z | ‖z‖ ∈ Icc r R} := fun z hz => h z hz
  have hc : IsCompact {z : Position | ‖z‖ ∈ Icc r R} :=
    (isCompact_closedBall (0:Position) R).of_isClosed_subset (isClosed_Icc.preimage continuous_norm)
      fun _ hz => mem_closedBall_zero_iff.mpr hz.2
  refine ⟨hw,.of_support_subset_isCompact hc hs,fun hz => ?_⟩
  have hu := (closure_minimal hs hc.isClosed) hz
  exact hr.not_ge (hu.1.trans_eq norm_zero)

theorem normal (hχ : Profile.Cutoff χ R) : ShellTest (fun z => fderiv ℝ χ z (-z)) := by
  refine of_band ((hχ.smooth.continuous_fderiv (by simp)).clm_apply continuous_id'.neg)
    (R := R) zero_lt_one fun z hz => ?_
  exact by_contra fun hh => hz (radial_weight_zero hχ hh)

theorem step (hχ : Profile.Cutoff χ R) (hr : 0 < r) :
    ShellTest (fun z => χ (r⁻¹ • z) - χ z) := by
  have hd : Continuous (fun z : Position => χ (r⁻¹ • z)) :=
    hχ.smooth.continuous.comp (show Continuous (fun z : Position => r⁻¹ • z) by fun_prop)
  refine of_band (hd.sub hχ.smooth.continuous) (R := max (R*r) R) (lt_min hr zero_lt_one)
    fun z hz => ⟨le_of_not_gt fun hu => hz ?_,le_of_not_gt fun hu => hz ?_⟩
  · rw [hχ.near hr (hu.le.trans (min_le_left _ _)),hχ.one _ (hu.le.trans (min_le_right _ _)),
      sub_self]
  rw [hχ.far hr ((le_max_left _ _).trans_lt hu),hχ.zero _ ((le_max_right _ _).trans_lt hu),
    sub_self]

theorem multiply (hw : ShellTest w) {u : Position → ℝ} (hu : Continuous u) :
    ShellTest (fun z => u z * w z) :=
  ⟨hu.mul hw.continuous,hw.compact.mul_left,fun hz => hw.away
    (tsupport_mul_subset_right (f := u) (g := w) hz)⟩

theorem zero (hw : ShellTest w) : w 0 = 0 :=
  by_contra fun h => hw.away (subset_tsupport w h)

theorem nonzero (hw : ShellTest w) : tsupport w ⊆ {z | z ≠ 0} := by
  rintro _ hz rfl
  exact hw.away hz

variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {g : Position → V}

theorem integrable (hw : ShellTest w) (hg : ContinuousOn g (tsupport w)) :
    Integrable (fun z => w z • g z) := by
  have hi : IntegrableOn (fun z => w z • g z) (tsupport w) :=
    (hw.continuous.continuousOn.smul hg).integrableOn_compact hw.compact.isCompact
  exact hi.integrable_of_forall_notMem_eq_zero fun z hz => by
    rw [image_eq_zero_of_notMem_tsupport hz,zero_smul]

omit [NormedSpace ℝ V] in
theorem scaled (hw : ShellTest w) (hr : r ≠ 0) (hg : ContinuousOn g {z | z ≠ 0}) :
    ContinuousOn (fun z => g (r • z)) (tsupport w) :=
  hg.comp (show Continuous (fun z : Position => r • z) by fun_prop).continuousOn
    (fun _ hz => smul_ne_zero hr (hw.nonzero hz))

theorem bound (hw : ShellTest w) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (F : Position → V) (C : ℝ), 0 ≤ C →
      (∀ z ∈ tsupport w, ‖F z‖ ≤ C) → ‖∫ z, w z • F z‖ ≤ M*C := by
  obtain ⟨B,hB⟩ := hw.compact.exists_bound_of_continuous hw.continuous
  have hp := (norm_nonneg _).trans (hB 0)
  refine ⟨B * volume.real (tsupport w),by positivity,fun F C hC hF => ?_⟩
  have hi : ∀ z, z ∉ tsupport w → w z • F z = 0 := fun _ hz => by
    rw [image_eq_zero_of_notMem_tsupport hz,zero_smul]
  rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hi]
  have hv (z : Position) (hz : z ∈ tsupport w) : ‖w z • F z‖ ≤ B*C := by
    rw [norm_smul]
    exact mul_le_mul (hB _) (hF z hz) (norm_nonneg _) hp
  exact (norm_setIntegral_le_of_norm_le_const (μ := volume) (f := fun z => w z • F z)
    hw.compact.isCompact.measure_lt_top hv).trans_eq (by ring)

end ShellTest
end UniqueCFT.Rigidity.Ward
end
