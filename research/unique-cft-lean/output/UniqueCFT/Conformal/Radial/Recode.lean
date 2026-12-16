module

public import UniqueCFT.Conformal.Radial.BoundedSeries
public import UniqueCFT.Conformal.Radial.Reduced
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A smoothing operator on the unit sphere can be used on every
local term after rescaling. Returning to the original sphere preserves
the support and the weighted boundedness of the full series. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Radial

open MeasureTheory Filter
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open Real (log)

variable {μ : FieldLaw} {Δ : ℝ} (hs : IsScaleCovariant μ Δ)
    {A : Space μ →L[ℝ] Space μ}

def Smoothing (A : Space μ →L[ℝ] Space μ) : Prop :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ w, Essential (A w) (C*‖w‖)

theorem Smoothing.add {B : Space μ →L[ℝ] Space μ}
    (ha : Smoothing A) (hb : Smoothing B) : Smoothing (A+B) := by
  obtain ⟨C,hC,h⟩ := ha
  obtain ⟨D,hD,h'⟩ := hb
  refine ⟨C+D,add_nonneg hC hD,fun w => ?_⟩
  unfold Essential at *
  filter_upwards [h w,h' w,Lp.coeFn_add (A w).val (B w).val] with ω h₁ h₂ he
  change |((A w).val+(B w).val) ω| ≤ _
  rw [he,Pi.add_apply,add_mul]
  exact (abs_add_le _ _).trans (add_le_add h₁ h₂)

theorem Smoothing.smul (ha : Smoothing A) {b : ℝ} (hb : 0 ≤ b) : Smoothing (b • A) := by
  obtain ⟨C,hC,h⟩ := ha
  refine ⟨b*C,mul_nonneg hb hC,fun w => ?_⟩
  rw [mul_assoc]
  exact (h w).smul hb

theorem Smoothing.comp (ha : Smoothing A) (G : Space μ →L[ℝ] Space μ) :
    Smoothing (A.comp G) := by
  obtain ⟨C,hC,h⟩ := ha
  refine ⟨C*‖G‖,by positivity,fun w => ?_⟩
  rw [mul_assoc]
  exact (h _).mono (mul_le_mul_of_nonneg_left (G.le_opNorm w) hC)

def onShell (A : Space μ →L[ℝ] Space μ) (r : ℝ) : Ambient μ →L[ℝ] Ambient μ :=
  (move hs (-log r)).toContinuousLinearMap.comp
    ((sphere μ).subtypeL.comp (A.comp (shell hs r)))

theorem onShell_apply (A : Space μ →L[ℝ] Space μ) (r : ℝ) (x : Ambient μ) :
    onShell hs A r x = move hs (-log r) (A (shell hs r x)).val := rfl

theorem onShell_local (A : Space μ →L[ℝ] Space μ) {r : ℝ} (hr : 0 < r) (x : Ambient μ) :
    onShell hs A r x ∈ localSpace μ (inside r) := by
  have h := move_inside hs (below_inside μ (A (shell hs r x)).property) (-log r)
  rw [neg_neg,Real.exp_log hr,mul_one] at h
  exact h

theorem onShell_bound {C : ℝ} (h : ∀ w, Essential (A w) (C*‖w‖))
    (r : ℝ) (x : Ambient μ) :
    ∀ᵐ ω ∂μ.toMeasure, |onShell hs A r x ω| ≤ C * ‖shell hs r x‖ := by
  rw [onShell_apply]
  filter_upwards [move_ae hs (-log r) (A (shell hs r x)).val,
    (sample_preserving hs (-log r)).quasiMeasurePreserving.ae (h (shell hs r x))]
    with ω he hω
  rw [he]
  exact hω

def recode (h : Smoothing A) : boundedSeries μ →ₗ[ℝ] boundedSeries μ where
  toFun f := ⟨fun j => onShell hs A (packetRadius j) (f.val j),by
    obtain ⟨C,hC,h'⟩ := h
    refine ⟨fun i => onShell_local hs A (packetRadius_pos i) _,fun i => C*‖f.val i‖,?_,?_⟩
    · intro i
      exact (onShell_bound hs h' _ _).mono fun _ hω =>
        hω.trans (mul_le_mul_of_nonneg_left (shell_le hs _ _) hC)
    · intro N
      have hb := (bounded_rapid f.property).2 N
      have hm : Summable (fun i : ℕ => (1+(i:ℝ))^N * ‖f.val i‖) := by
        refine Summable.of_nonneg_of_le (fun _ => by positivity) (fun i => ?_) hb
        refine mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) ?_ N) (norm_nonneg _)
        unfold packetRadius
        linarith only [Nat.cast_nonneg (α := ℝ) i]
      simpa only [mul_left_comm C] using hm.mul_left C⟩
  map_add' f g := Subtype.ext (funext fun j => map_add (onShell hs A (packetRadius j)) (f.val j) (g.val j))
  map_smul' c f := Subtype.ext (funext fun j => map_smul (onShell hs A (packetRadius j)) c (f.val j))

theorem shell_recode (h : Smoothing A) (f : boundedSeries μ) (j : ℕ) :
    shell hs (packetRadius j) ((recode hs h f).val j) =
      A (shell hs (packetRadius j) (f.val j)) :=
  shell_at _ _ _

end UniqueCFT.Radial
end
