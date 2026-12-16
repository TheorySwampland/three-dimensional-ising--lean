module

public import UniqueCFT.Geometry.LoopRadius
public import UniqueCFT.Geometry.LoopSine
import Mathlib.Analysis.Calculus.BumpFunction.FiniteDimension

/-! A smooth compact probability test on (R,r) induces ordinary
two-variable tests on every pair used in the four-arc argument. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Radius

open MeasureTheory Filter Set
open scoped ContDiff Topology

/-- The first coordinate divided by the positive second coordinate is
strictly between the two indicated bounds. -/
def sector (lo hi : ℝ) : Set Plane := {p | 0 < p.2 ∧ lo * p.2 < p.1 ∧ p.1 < hi * p.2}

theorem inner_sector : MapsTo inner (sector (1/2) 2) (sector (1/2) 2) := by
  rintro ⟨R, r⟩ ⟨hr, hl, hu⟩
  change 0 < R ∧ 1/2 * R < r ∧ r < 2 * R
  dsimp at *
  constructor <;> [linarith; constructor <;> linarith]

theorem lower_sector : MapsTo lower (sector (1/2) 2) (sector (5/2) 4) := by
  rintro ⟨R, r⟩ ⟨hr, hl, hu⟩
  change 0 < r ∧ 5/2 * r < R + 2 * r ∧ R + 2 * r < 4 * r
  dsimp at *
  exact ⟨hr, by linarith, by linarith⟩

theorem outer_sector : MapsTo outer (sector (1/2) 2) (sector 2 5) := by
  rintro ⟨R, r⟩ ⟨hr, hl, hu⟩
  change 0 < R ∧ 2 * R < R + 2 * r ∧ R + 2 * r < 5 * R
  dsimp at *
  exact ⟨by linarith, by linarith, by linarith⟩

/-- A smooth probability density supported strictly inside a radial sector. -/
structure Test (s : Set Plane) (χ : Plane → ℝ) : Prop where
  smooth : ContDiff ℝ ∞ χ
  compact : HasCompactSupport χ
  support : tsupport χ ⊆ s
  nonneg : ∀ p, 0 ≤ χ p
  unit : (∫ p, χ p) = 1

variable {s t : Set Plane} {χ : Plane → ℝ}

/-- A common test can be chosen in any prescribed neighborhood of (1,1). -/
theorem exists_near (hs : s ∈ 𝓝 ((1, 1) : Plane)) :
    ∃ χ, Test (sector (1/2) 2) χ ∧ tsupport χ ⊆ s := by
  have hsec : sector (1/2) 2 ∈ 𝓝 ((1, 1) : Plane) := by
    have ho : IsOpen (sector (1/2) 2) :=
      (isOpen_lt continuous_const continuous_snd).inter
        ((isOpen_lt (continuous_const.mul continuous_snd) continuous_fst).inter
          (isOpen_lt continuous_fst (continuous_const.mul continuous_snd)))
    exact ho.mem_nhds (by norm_num [sector])
  obtain ⟨f, hf, hc, hd, hr, h₀⟩ :=
    exists_contDiff_tsupport_subset (n := ⊤) (inter_mem hs hsec)
  have hn : 0 ≤ f := fun p => (hr (mem_range_self p)).1
  have hp : 0 < ∫ p, f p :=
    hd.continuous.integral_pos_of_hasCompactSupport_nonneg_ne_zero hc hn
      (h₀.trans_ne one_ne_zero)
  let c := (∫ p, f p)⁻¹
  have hb := (tsupport_mul_subset_right (f := fun _ => c) (g := f)).trans hf
  refine ⟨fun p => c * f p, ⟨contDiff_const.mul hd, hc.mul_left, hb.trans inter_subset_right,
    fun p => mul_nonneg (inv_nonneg.mpr hp.le) (hn p), ?_⟩, hb.trans inter_subset_left⟩
  rw [integral_const_mul, inv_mul_cancel₀ hp.ne']

theorem Test.pushforward (h : Test s χ) {e : Plane ≃ₗ[ℝ] Plane} (he : MapsTo e s t) :
    Test t (push e χ) where
  smooth := Radius.smooth e h.smooth
  compact := Radius.compact e h.compact
  support := by
    intro p hp
    simpa using he (h.support (Radius.support e χ hp) : e.symm p ∈ s)
  nonneg p := mul_nonneg (abs_nonneg _) (h.nonneg _)
  unit := (mass _ _).trans h.unit

/-- Simultaneous pushforwards of the same test. -/
theorem Test.pairs (h : Test (sector (1/2) 2) χ) :
    Test (sector (1/2) 2) (push inner χ) ∧
    Test (sector (5/2) 4) (push lower χ) ∧
    Test (sector 2 5) (push outer χ) :=
  ⟨h.pushforward inner_sector, h.pushforward lower_sector, h.pushforward outer_sector⟩

variable {ι : Type*} {l : Filter ι} {f : ι → Plane → ℝ}

/-- A signed error established for arbitrary tests in the image
sector may be used in the common (R,r) test. The filter is unchanged. -/
theorem Test.pull (h : Test s χ) {e : Plane ≃ₗ[ℝ] Plane} (he : MapsTo e s t)
    (hf : ∀ ψ, Test t ψ → TestedNull l (fun _ => volume) (fun i p => ψ p * f i p)) :
    TestedNull l (fun _ => volume) (fun i p => χ p * f i (e p)) := by
  have hi := hf _ (h.pushforward he)
  exact ⟨hi.finite.mono fun i hfi => (integrable e χ (f i)).mpr hfi,
    Tendsto.congr (fun i => (change e χ (f i)).symm) hi.small⟩

end UniqueCFT.Geometry.Radius
end
