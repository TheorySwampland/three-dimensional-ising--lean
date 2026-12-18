module

public import StressTensor.Shear.Exterior
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Extraction of an exact degree-three direction from a family of
compatible local point readings. A separate scaling law for this family
is unnecessary. Its cubic norm bound at small scales suffices. -/

@[expose] public section
noncomputable section
namespace StressTensor.Shear

open UniqueCFT.Radial Filter
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (exp exp_pos log)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ r R : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hcf : IsConformalField μ Δ)

/-- Testable properties of a local shear. The exterior compatibility is
assumed only for pairings, and the readings may lie off the sphere. -/
structure LocalReading (w : ℝ → Ambient μ) : Prop where
  supported : ∀ r, 0 < r → w r ∈ localSpace μ (inside r)
  character : ∀ r, 0 < r → LocalSector hμ (w r)
  paired : ∀ r R, 0 < r → r ≤ R → ∀ G ∈ localSpace μ (outside R), ⟪w r,G⟫ = ⟪w R,G⟫
  bound : ∃ C : ℝ, ∀ r, 0 < r → ‖w r‖ ≤ C / r^3

/-- A nonzero shear tested by one exterior reading, independently of
any formula for the stress-magnetic three-point coefficient. -/
def Detected (w : ℝ → Ambient μ) : Prop :=
  ∃ R : ℝ, 0 < R ∧ ∃ G ∈ localSpace μ (outside R), ⟪w R,G⟫ ≠ 0

/-- Exact eigendirection, with its full double-reflection character. -/
structure Direction (x : Space μ) : Prop where
  sector : Sector hμ x
  mode : Mode hs 3 x
  nonzero : x ≠ 0

variable {hμ} {w : ℝ → Ambient μ}

theorem LocalReading.shell_eq (hw : LocalReading hμ w)
    (hr : 0 < r) (hb : r ≤ R) :
    shell hs R (w r) = shell hs R (w R) := by
  apply ext_inner_right ℝ
  intro y
  rw [shell_apply,shell_apply,Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,
    Submodule.inner_orthogonalProjectionOnto_eq_of_mem_right,move_inner,move_inner]
  have h := move_outside hs (below_outside μ y.property) (-log R)
  rw [neg_neg,Real.exp_log (hr.trans_le hb),mul_one] at h
  exact hw.paired _ _ hr hb _ h

theorem LocalReading.transfer (hw : LocalReading hμ w) (hr : 0 < r) (hb : r ≤ R) :
    shell hcf.1 R (w R) = S hcf.1 (log R - log r) (shell hcf.1 r (w r)) := by
  rw [← hw.shell_eq hcf.1 hr hb,shell_grow hμ hcf hr hb (hw.supported _ hr)]

private theorem cancel_cubic {t δ C R : ℝ} (hR : 0 < R) :
    exp (-t*(3+δ)) * (C / (R * exp (-t))^3) = exp (-(δ*t)) * (C / R^3) := by
  rw [show -t*(3+δ) = 3*(-t) + -(δ*t) by ring,Real.exp_add,
    show exp (3*(-t)) = exp (-t)^3 by simpa using Real.exp_natCast_mul 3 (-t)]
  have hp := exp_pos (-t)
  field_simp

theorem LocalReading.pure (hw : LocalReading hμ w) (h : Exclusion hμ hcf.1)
    (hR : 0 < R) :
    component hcf.1 3 (shell hcf.1 R (w R)) = shell hcf.1 R (w R) := by
  obtain ⟨δ,hδ,he⟩ := strict_remainder hcf h
  obtain ⟨C,hC⟩ := hw.bound
  have ht : Tendsto (fun t : ℝ => exp (-(δ*t))) atTop (𝓝 0) :=
    Real.tendsto_exp_neg_atTop_nhds_zero.comp (tendsto_id.const_mul_atTop hδ)
  have hh := ht.mul_const (C / R^3)
  rw [zero_mul] at hh
  symm
  apply sub_eq_zero.mp
  apply norm_eq_zero.mp
  apply le_antisymm _ (norm_nonneg _)
  refine ge_of_tendsto hh ?_
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
  let r := R * exp (-t)
  have hr : 0 < r := mul_pos hR (exp_pos _)
  have hb : r ≤ R := mul_le_of_le_one_right hR.le (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht))
  have hlog : log R - log r = t := by
    rw [show r = _ from rfl,Real.log_mul hR.ne' (exp_pos _).ne',Real.log_exp]
    ring
  have hz := hw.transfer hcf hr hb
  rw [hlog] at hz
  rw [hz,component_scale hμ hcf 3 ht]
  exact (he _ ht _ ((hw.character r hr).on_shell hcf.1 r)).trans
    ((mul_le_mul_of_nonneg_left ((shell_le hcf.1 r (w r)).trans (hC r hr)) (exp_pos _).le).trans_eq (cancel_cubic (δ := δ) hR))

theorem LocalReading.mode (hw : LocalReading hμ w) (h : Exclusion hμ hcf.1)
    (hR : 0 < R) : Mode hcf.1 3 (shell hcf.1 R (w R)) := by
  exact hw.pure hcf h hR ▸ component_mode hμ hcf 3 (shell hcf.1 R (w R))

theorem LocalReading.scaling (hw : LocalReading hμ w) (h : Exclusion hμ hcf.1)
    (hr : 0 < r) (hb : r ≤ R) :
    shell hcf.1 R (w R) = (r/R)^3 • shell hcf.1 r (w r) := by
  rw [hw.transfer hcf hr hb,hw.mode hcf h hr _ (sub_nonneg.mpr (Real.log_le_log hr hb)),
    exponential_cube hr (hr.trans_le hb)]

theorem LocalReading.exists_direction (hw : LocalReading hμ w) (h : Exclusion hμ hcf.1)
    (hd : Detected w) : ∃ u : Space μ, Direction hμ hcf.1 u := by
  obtain ⟨R,hR,G,hG,hpair⟩ := hd
  refine ⟨shell hcf.1 R (w R),
    (hw.character R hR).on_shell hcf.1 R, hw.mode hcf h hR, ?_⟩
  intro hz
  have he := predict_norm hμ hcf hR (hw.supported R hR)
  rw [hz,norm_zero] at he
  apply hpair
  rw [← predict_inner _ hG,norm_eq_zero.mp he,inner_zero_left]

end StressTensor.Shear
end
