module

public import UniqueCFT.Conformal.Radial.Strong
import UniqueCFT.Conformal.Modular.Locality.Sample
import Mathlib.Tactic.Abel

/-! Positive similarities as real isometries of the ambient field
space. The action moves supports by x ↦ r • x + c. Translation and
dilation therefore obey the semidirect product identity. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open MeasureTheory Filter Coupling QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (exp exp_pos log)
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw} {Δ : ℝ}
    (hμ : IsSubsequentialScalingLimit ν p a μ) (hs : IsScaleCovariant μ Δ)
    {r s : ℝ} {c d : Point 2}

theorem shift_ae (v : Point 2) (x : Ambient μ) :
    shiftLp hμ v x =ᵐ[μ.toMeasure] x ∘ shift v :=
  Lp.coeFn_compMeasurePreserving x (shift_preserving hμ v)

@[simp] theorem shiftLp_zero (x : Ambient μ) : shiftLp hμ 0 x = x := by
  apply Lp.ext
  exact (shift_ae hμ 0 x).trans (Eventually.of_forall fun ω => congrArg x (shift_zero ω))

theorem shiftLp_add (c d : Point 2) (x : Ambient μ) :
    shiftLp hμ c (shiftLp hμ d x) = shiftLp hμ (c+d) x := by
  apply Lp.ext
  refine ((shift_ae hμ c _).trans ((shift_preserving hμ c).quasiMeasurePreserving.ae_eq_comp
    (shift_ae hμ d x))).trans (EventuallyEq.trans ?_ (shift_ae hμ (c+d) x).symm)
  exact Eventually.of_forall fun ω => congrArg x (by
    rw [GNS.Spectrum.Wick.Locality.compose_shift,add_comm d c])

theorem shiftLp_continuous (x : Ambient μ) : Continuous (fun c => shiftLp hμ c x) := by
  apply continuous_iff_continuousAt.mpr
  intro c
  have ht : Tendsto (fun d : Point 2 => d-c) (𝓝 c) (𝓝 0) := by
    simpa using (continuous_id.tendsto c).sub_const c
  refine ((tendsto_shiftLp hμ (shiftLp hμ c x)).comp ht).congr fun d => ?_
  rw [Function.comp_apply,shiftLp_add,sub_add_cancel]

theorem sample_shift (t : ℝ) (v : Point 2) (ω : TemperedField) :
    shift v (sample Δ t ω) = sample Δ t (shift (exp (-t) • v) ω) := by
  ext f
  rw [shift_apply,sample_apply,sample_apply,shift_apply]
  apply congrArg ω
  apply SchwartzMap.ext
  intro x
  rw [Diamond.scaleTest_apply,SchwartzMap.compSubConstCLM_apply,
    SchwartzMap.compSubConstCLM_apply,Diamond.scaleTest_apply,neg_neg,smul_sub,
    smul_smul,Real.exp_neg,mul_inv_cancel₀ (exp_pos _).ne',one_smul]

theorem move_shift (t : ℝ) (c : Point 2) (x : Ambient μ) :
    move hs t (shiftLp hμ c x) = shiftLp hμ (exp (-t) • c) (move hs t x) := by
  apply Lp.ext
  refine ((move_ae hs t _).trans ((sample_preserving hs t).quasiMeasurePreserving.ae_eq_comp
    (shift_ae hμ c x))).trans ?_
  refine EventuallyEq.trans ?_ ((shift_ae hμ _ _).trans
    ((shift_preserving hμ _).quasiMeasurePreserving.ae_eq_comp (move_ae hs t x))).symm
  exact Eventually.of_forall fun ω => congrArg x (sample_shift _ _ ω)

def place (c : Point 2) (r : ℝ) : Ambient μ →ₗᵢ[ℝ] Ambient μ :=
  (shiftLp hμ c).comp (move hs (-log r))

def unplace (c : Point 2) (r : ℝ) : Ambient μ →ₗᵢ[ℝ] Ambient μ :=
  (move hs (log r)).comp (shiftLp hμ (-c))

theorem place_apply (c : Point 2) (r : ℝ) (x : Ambient μ) :
    place hμ hs c r x = shiftLp hμ c (move hs (-log r) x) := rfl

theorem unplace_apply (c : Point 2) (r : ℝ) (x : Ambient μ) :
    unplace hμ hs c r x = move hs (log r) (shiftLp hμ (-c) x) := rfl

@[simp] theorem place_unplace (c : Point 2) (r : ℝ) (x : Ambient μ) :
    place hμ hs c r (unplace hμ hs c r x) = x := by
  rw [place_apply,unplace_apply,← move_add,neg_add_cancel,move_zero,
    shiftLp_add,add_neg_cancel,shiftLp_zero]

@[simp] theorem unplace_place (c : Point 2) (r : ℝ) (x : Ambient μ) :
    unplace hμ hs c r (place hμ hs c r x) = x := by
  rw [place_apply,unplace_apply,shiftLp_add,neg_add_cancel,shiftLp_zero,
    ← move_add,add_neg_cancel,move_zero]

theorem place_comp (hr : 0 < r) (hs' : 0 < s) (c d : Point 2) (x : Ambient μ) :
    place hμ hs c r (place hμ hs d s x) = place hμ hs (c+r • d) (r*s) x := by
  rw [place_apply,place_apply,place_apply,move_shift,neg_neg,Real.exp_log hr,
    shiftLp_add,← move_add,Real.log_mul hr.ne' hs'.ne',neg_add]

theorem place_continuous (r : ℝ) (x : Ambient μ) :
    Continuous (fun c => place hμ hs c r x) :=
  shiftLp_continuous hμ _

end UniqueCFT.Radial
end
