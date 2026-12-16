module

public import UniqueCFT.Observation.Entropy.Patch
public import UniqueCFT.Observation.MaskLog
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A common parameter window for the full and chart deformation paths.
The window may shrink with the macroscopic parameters. Its size does not
enter the constants for the patch or likelihood estimates. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory

variable {b c : Point 2} {R κ : ℝ} {s : Scale}

/-- Diameter estimate in the Euclidean parameter metric. -/
theorem parameter_diameter (hb : radius b ≤ R) (hc : radius c ≤ R) :
    radius (b - c) ≤ 2 * R := by
  have hb₀ : 0 ≤ radius b := Real.sqrt_nonneg _
  have hc₀ : 0 ≤ radius c := Real.sqrt_nonneg _
  have hR := hb₀.trans hb
  have he : sqLength (b - c) + sqLength (b + c) = 2 * sqLength b + 2 * sqLength c := by
    simp only [sqLength, sub_dotProduct, dotProduct_sub, add_dotProduct, dotProduct_add]
    ring
  have hb' := pow_le_pow_left₀ hb₀ hb 2
  have hc' := pow_le_pow_left₀ hc₀ hc 2
  have hp : 0 ≤ sqLength (b + c) := by rw [← radius_sq]; exact sq_nonneg _
  rw [radius_sq] at hb' hc'
  apply le_of_sq_le_sq _ (by positivity)
  rw [radius_sq]
  linarith

/-- Smallness of 4hLN suffices for every displacement in the full window. -/
theorem full_parameter_budget (hs : 4 * (s.h * s.L) * s.N ≤ κ)
    (hb : radius b ≤ 2 * (s.h * s.L) / s.L) (hc : radius c ≤ 2 * (s.h * s.L) / s.L) :
    s.N * s.L * radius (b - c) ≤ κ := by
  have hl := s.L_pos
  refine (mul_le_mul_of_nonneg_left (parameter_diameter hb hc)
    (mul_nonneg s.N_pos.le hl.le)).trans (le_trans ?_ hs)
  exact le_of_eq (by field_simp; ring)

/-- Since M ≤ N, the same condition covers every local displacement. -/
theorem chart_parameter_budget (hs : 4 * (s.h * s.L) * s.N ≤ κ)
    (hb : radius b ≤ 2 * (s.h * s.L) / s.M) (hc : radius c ≤ 2 * (s.h * s.L) / s.M) :
    s.M ^ 2 * radius (b - c) ≤ κ := by
  have hm := s.M_pos
  have hn := s.hh
  have hl := s.L_pos
  calc
    _ ≤ s.M ^ 2 * (2 * (2 * (s.h * s.L) / s.M)) :=
      mul_le_mul_of_nonneg_left (parameter_diameter hb hc) (sq_nonneg _)
    _ = 4 * (s.h * s.L) * s.M := by field_simp; ring
    _ ≤ 4 * (s.h * s.L) * s.N := mul_le_mul_of_nonneg_left s.hMN (by positivity)
    _ ≤ _ := hs

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)]
    {l : Filter ι} {μ : ∀ i, Measure (Ω i)} {ℓ : ∀ i, Point 2 → Ω i → ℝ}
    {C A B : ℝ} {k : ℕ}

/-- Full paths use the layered dyadic geometry at the indicated pair of
parameters. Endpoints and intermediates are observables on the same
microscopic input space. -/
def FullLogPatches (s : Scale) (k : ℕ) (l : Filter ι) (μ : ∀ i, Measure (Ω i))
    (ℓ : ∀ i, Point 2 → Ω i → ℝ) (C A κ : ℝ) : Prop :=
  ∀ b c : Point 2, radius b ≤ 2 * (s.h * s.L) / s.L → radius c ≤ 2 * (s.h * s.L) / s.L →
    s.N * s.L * radius (b - c) ≤ κ →
    ∃ (X : ℕ → ∀ i, Ω i → ℝ) (n : ℕ → ℕ),
      X 0 = (fun i => ℓ i c) ∧ X (patchOffset n (k + 1)) = (fun i => ℓ i b) ∧
      (∀ j ≤ k, (n j : ℝ) ≤ C * s.N ^ 3) ∧
      ∀ j ≤ k, ∀ t < n j, LimL2Bound l μ
        (fun i x => X (patchOffset n j + t + 1) i x - X (patchOffset n j + t) i x)
        (A * (s.N * patchRadius j * radius (b - c)) ^ (1 - s.δ))

/-- Local paths require just one family of patches in the chart. -/
def ChartLogPatches (s : Scale) (l : Filter ι) (μ : ∀ i, Measure (Ω i))
    (ℓ : ∀ i, Point 2 → Ω i → ℝ) (C A κ : ℝ) : Prop :=
  ∀ b c : Point 2, radius b ≤ 2 * (s.h * s.L) / s.M → radius c ≤ 2 * (s.h * s.L) / s.M →
    s.M ^ 2 * radius (b - c) ≤ κ →
    ∃ (X : ℕ → ∀ i, Ω i → ℝ) (n : ℕ), X 0 = (fun i => ℓ i c) ∧
      X n = (fun i => ℓ i b) ∧ (n : ℝ) ≤ C * s.M ^ 3 ∧
      ∀ t < n, LimL2Bound l μ (fun i x => X (t + 1) i x - X t i x)
        (A * (s.M ^ 2 * radius (b - c)) ^ (1 - s.δ))

theorem FullLogPatches.deformation (hp : FullLogPatches s k l μ ℓ C A κ)
    (hA : 0 ≤ A) (hB : C * A ≤ B) (hL : layerRadius k = s.L)
    (hs : 4 * (s.h * s.L) * s.N ≤ κ) :
    LimLogDeformation l μ ℓ (B * s.N ^ 4 * s.L) (2 * (s.h * s.L) / s.L) (1 - s.δ) := by
  intro b c hb hc
  obtain ⟨X, n, h₀, h₁, hn, hstep⟩ := hp b c hb hc (full_parameter_budget hs hb hc)
  have hr : 0 ≤ radius (b - c) := Real.sqrt_nonneg _
  have h := LimL2Bound.global_change X n k hA s.hN hr s.hδ hn hstep
  unfold layerRadius at hL
  rw [h₀, h₁, hL] at h
  exact h.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_right hB (by positivity)) s.L_pos.le) (Real.rpow_nonneg hr _))

theorem ChartLogPatches.deformation (hp : ChartLogPatches s l μ ℓ C A κ)
    (hA : 0 ≤ A) (hB : C * A ≤ B) (hs : 4 * (s.h * s.L) * s.N ≤ κ) :
    LimLogDeformation l μ ℓ (B * s.M ^ 5) (2 * (s.h * s.L) / s.M) (1 - s.δ) := by
  intro b c hb hc
  obtain ⟨X, n, h₀, h₁, hn, hstep⟩ := hp b c hb hc (chart_parameter_budget hs hb hc)
  have hr : 0 ≤ radius (b - c) := Real.sqrt_nonneg _
  have h := LimL2Bound.local_change X n hA s.hM hr s.hδ hn hstep
  rw [h₀, h₁] at h
  exact h.mono (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hB
    (pow_nonneg s.M_pos.le _)) (Real.rpow_nonneg hr _))

namespace Tiling.MaskedLog

variable {N M K : ℕ} {D : ∀ i, MaskedLog N M K (Ω i)}

/-- Both mask deformation requirements follow in the same observation
window. The patch paths may be chosen individually for each mask. -/
theorem Deformation.of_patches (hA : 0 ≤ A) (hB : C * A ≤ B) (hL : layerRadius K = s.L)
    (hs : 4 * (s.h * s.L) * s.N ≤ κ)
    (hf : ∀ S, FullLogPatches s K l μ (fun i => (D i).full ((gridMask N M K).region S)) C A κ)
    (hc : ∀ p : ↥(grid N K), p.val ∉ frozen N M K → ∀ S,
      ChartLogPatches s l μ (fun i => (D i).chart p ((gridMask N M K).region S)) C A κ) :
    Deformation s l μ D B (2 * (s.h * s.L)) :=
  ⟨fun S => (hf S).deformation hA hB hL hs, fun p hp S => (hc p hp S).deformation hA hB hs⟩

end Tiling.MaskedLog
end UniqueCFT.Observation
end
