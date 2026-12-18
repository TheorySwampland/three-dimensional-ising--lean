module

public import StressTensor.Local.Embed
public import StressTensor.Local.Support.Main
import UniqueCFT.Lattice.Fusion.Leg.Regular
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Moving subsets of the observation grid sandwiched between two cubes.
The support condition is on the sampled sites, before extending by zero. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Support

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (mem_box_iff_latticeRadius_le)
open scoped Topology

def sample (s : ℕ) (D : Finset Site) (φ : RealTest) : Affine.Space D :=
  WithLp.toLp 2 fun i : ↥D =>
    (Real.sqrt ((s:ℝ)^3))⁻¹ * φ (latticePoint (s:ℝ)⁻¹ i.val)

theorem project_sample {s L : ℕ} {D : Finset Site} (h : D ⊆ Grid.Box s L) (φ : RealTest) :
    project (embed h) (Fourier.sample s L φ) = sample s D φ := by
  rw [project_eq, embed_read]
  rfl

def Fits (s : ℕ → ℕ) (D : ℕ → Finset Site) (R : ℝ) : Prop :=
  ∀ δ : ℝ, 0 < δ → ∀ᶠ n in atTop, ∀ i : Site,
    (‖latticePoint (s n:ℝ)⁻¹ i‖ ≤ R-δ → i ∈ D n) ∧
    (i ∈ D n → ‖latticePoint (s n:ℝ)⁻¹ i‖ ≤ R+δ)

variable {s : ℕ → ℕ} {D : ℕ → Finset Site} {L : ℕ} {R : ℝ} {φ : RealTest}

theorem fits_box (hs : Tendsto s atTop atTop) {b : ℕ → ℝ} (hR : 0 < R)
    (hb : Tendsto (fun n => b n/(s n:ℝ)) atTop (𝓝 R)) :
    Fits s (fun n => box ⌊b n⌋₊) R := by
  intro δ hδ
  filter_upwards [hs.eventually (eventually_gt_atTop 0), hb.eventually_le_const (lt_add_of_pos_right R hδ),
    hb.eventually_const_le (sub_lt_self R hδ), hb.eventually_const_le hR] with n hn hu hl hn' i
  have hp : 0 < (s n:ℝ) := by exact_mod_cast hn
  have hv : 0 ≤ b n := by simpa using (le_div_iff₀ hp).mp hn'
  have he : i ∈ box ⌊b n⌋₊ ↔ ‖latticePoint (s n:ℝ)⁻¹ i‖ ≤ b n/(s n:ℝ) := by
    rw [UniqueCFT.Fusion.scaled_norm (inv_pos.mpr hp), ← div_eq_inv_mul,
      div_le_div_iff_of_pos_right hp]
    exact mem_box_iff_latticeRadius_le.trans (Nat.le_floor_iff hv)
  exact ⟨fun h => he.mpr (h.trans hl), fun h => (he.mp h).trans hu⟩

theorem fits_physical (hs : Tendsto s atTop atTop) {a : ℕ → ℝ} {C h : ℝ}
    (hC : 0 < C) (hh : 0 < h) (ha : Tendsto (fun n => a n*(s n:ℝ)) atTop (𝓝 h)) :
    Fits s (fun n => box ⌊C/a n⌋₊) (C/h) := by
  refine fits_box hs (div_pos hC hh) ?_
  simp_rw [div_div]
  exact tendsto_const_nhds.div ha hh.ne'

theorem Fits.covers (h : Fits s D R)
    (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < R}) :
    ∀ᶠ n in atTop, ∀ i : Site, i ∉ D n → φ (latticePoint (s n:ℝ)⁻¹ i) = 0 := by
  by_cases hn : (tsupport (φ : Point 2 → ℝ)).Nonempty
  · have hc : IsCompact (tsupport (φ : Point 2 → ℝ)) :=
      (isCompact_closedBall (0 : Point 2) R).of_isClosed_subset (isClosed_tsupport _)
        (fun _ hx => Metric.mem_closedBall.mpr (by rw [dist_zero_right]; exact (hφ hx).le))
    obtain ⟨x,hx,hmax⟩ := hc.exists_isMaxOn hn continuous_norm.continuousOn
    have hx' : ‖x‖ < R := hφ hx
    filter_upwards [h (R-‖x‖) (sub_pos.mpr hx')] with n h' i hi
    by_contra he
    apply hi
    apply (h' i).1
    rw [sub_sub_cancel]
    exact hmax (subset_tsupport _ he)
  exact Eventually.of_forall fun n i _ => by_contra fun he => hn ⟨_,subset_tsupport _ he⟩

theorem Fits.embed_sample (h : Fits s D R) (hD : ∀ n, D n ⊆ Grid.Box (s n) L)
    (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < R}) :
    ∀ᶠ n in atTop, embed (hD n) (sample (s n) (D n) φ) = Fourier.sample (s n) L φ := by
  filter_upwards [h.covers hφ] with n hn
  ext i
  rw [embed_apply, extension, Fourier.sample_apply]
  split
  · rfl
  · next hi => rw [hn _ hi, mul_zero]

theorem Fits.lift_limit (h : Fits s D R) (hs : Tendsto s atTop atTop)
    (hD : ∀ n, D n ⊆ Grid.Box (s n) L) (hR : R ≤ (L:ℝ))
    (hφ : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < R}) :
    Tendsto (fun n => Grid.siteLift (s n) L (embed (hD n) (sample (s n) (D n) φ)))
      atTop (𝓝 (φ.toLp 2 volume)) := by
  have hu : tsupport (φ : Point 2 → ℝ) ⊆ {x | ‖x‖ < (L:ℝ)} :=
    fun _ hx => (hφ hx).trans_le hR
  exact ((Fourier.lift_tendsto hu).comp hs).congr' ((h.embed_sample hD hφ).mono
    fun n hn => congrArg (Grid.siteLift (s n) L) hn.symm)

end StressTensor.Local.Support
end
