module

public import UniqueCFT.Analysis.Rigidity.Arc.Bilinear
public import UniqueCFT.Analysis.Rigidity.Curl
import Mathlib.Analysis.Normed.Module.RCLike.Basic
import Mathlib.Topology.Order.Compact
import Mathlib.Tactic.Ring

/-! From scalar skew entries of an analytic field to the uniform real
bounds required by the circulation argument. No symmetry is needed off
the origin. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Rigidity.Arc

open Filter Module Metric
open scoped Topology

variable {E R ι σ : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {G : E → E →L[ℝ] E →L[ℝ] ℝ} {F : E → E}

theorem coercive [FiniteDimensional ℝ E] {B : E →L[ℝ] E →L[ℝ] ℝ}
    (hp : ∀ u : E, u ≠ 0 → 0 < B u u) :
    ∃ κ > (0:ℝ), ∀ u, κ * ‖u‖^2 ≤ B u u := by
  let := FiniteDimensional.proper ℝ E
  have h : Continuous (fun u : E => B u u) := B.continuous.clm_apply continuous_id
  have h' (u : E) (hu : u ∈ sphere (0:E) 1) : 0 < B u u := by
    apply hp
    rintro rfl
    simp at hu
  obtain ⟨κ,hκ,hb⟩ := (isCompact_sphere (0:E) 1).exists_forall_le' h.continuousOn h'
  refine ⟨κ,hκ,?_⟩
  intro u
  by_cases hu : u = 0
  · simp [hu]
  let v := ‖u‖⁻¹ • u
  have hv : v ∈ sphere (0:E) 1 := mem_sphere_zero_iff_norm.mpr
    (norm_smul_inv_norm (𝕜 := ℝ) hu)
  have he : ‖u‖ • v = u := smul_inv_smul₀ (norm_ne_zero_iff.mpr hu) _
  calc
    κ * ‖u‖^2 ≤ B v v * ‖u‖^2 := mul_le_mul_of_nonneg_right (hb v hv) (sq_nonneg _)
    _ = B (‖u‖ • v) (‖u‖ • v) := by
      rw [map_smul B ‖u‖ v,smul_apply,map_smul (B v) ‖u‖ v,smul_eq_mul,smul_eq_mul]
      ring
    _ = B u u := by rw [he]

def skew (G : E → E →L[ℝ] E →L[ℝ] ℝ) (F : E → E) (x : E) : E →L[ℝ] E →L[ℝ] ℝ :=
  let B := (G x).comp (fderiv ℝ F x)
  B - B.flip

theorem skew_apply (x u v : E) :
    skew G F x u v = G x (fderiv ℝ F x u) v - G x (fderiv ℝ F x v) u := rfl

variable [CommRing R] [Finite ι] {φ : R →+* Filter.Germ (𝓝 (0:E)) ℂ}

theorem BoundedImage.skew_estimate (g : BoundedImage φ) (b : Basis ι ℝ E)
    {f : σ → R} (hf : ∀ i, f i ∈ g.control (fun x => ‖F x‖))
    (hb : ∀ i j, ∃ h : R, Dependent f h ∧
      φ h = ↑(fun x => (skew G F x (b i) (b j) : ℂ))) :
    ∃ A : ℝ, ∀ᶠ x in 𝓝 (0:E), ∀ a c,
      |G x (fderiv ℝ F x a) c - G x (fderiv ℝ F x c) a| ≤ A*‖F x‖*‖a‖*‖c‖ := by
  simpa only [Real.norm_eq_abs,skew_apply] using
    g.bilinear (F := F) (B := skew G F) b hf hb

theorem BoundedImage.relative [FiniteDimensional ℝ E] (g : BoundedImage φ)
    (b : Basis ι ℝ E) {f : ι → R}
    (hG : ContDiffAt ℝ 1 G 0) (hF : ContDiffAt ℝ 1 F 0)
    (hz : F 0 = 0) (hd : HasFDerivAt F (0 : E →L[ℝ] E) 0)
    (hp : ∀ u : E, u ≠ 0 → 0 < G 0 u u)
    (hf : ∀ i, φ (f i) = ↑(fun x => (b.repr (F x) i : ℂ)))
    (hb : ∀ i j, ∃ h : R, Dependent f h ∧
      φ h = ↑(fun x => (skew G F x (b i) (b j) : ℂ))) :
    Relative G F := by
  refine ⟨hG,hF,hz,hd,coercive hp,g.skew_estimate (f := f) b ?_ hb⟩
  exact fun i => g.coordinate (F := F) (b.coord i).toContinuousLinearMap (hf i)

end UniqueCFT.Rigidity.Arc
end
