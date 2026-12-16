module

public import UniqueCFT.Lattice.Report.Annulus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-! Fixed concentric shells over a field neighborhood. The observation
length is a constant physical distance divided by the mesh. The same
finite vector screens every pair of inner and outer finite records. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Annulus

open MeasureTheory Filter Sharp QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius translationSite)
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
  {r R ε : ℝ}

def Across {I : Type} [Fintype I] (ν : CriticalState) (p : NormalizationTest)
    (r R ε a : ℝ) (W : TemperedField → EuclideanSpace ℝ I) : Prop :=
  Transfer.Reads (zone r R a) (W ∘ normalizedMagnetization ν p a) ∧
  ∃ S : SpinConfiguration → EuclideanSpace ℝ I,
    Transfer.Reads (zone r R a) S ∧
    (∫ σ, ‖S σ - W (normalizedMagnetization ν p a σ)‖ ∂ν.val.toMeasure) ≤ ε ∧
    ∀ (A H T : Finset Site), A ⊆ core r a →
      (∀ j ∈ H, radius R a ≤ latticeRadius j) → A ⊆ T → H ⊆ T → zone r R a ⊆ T →
        Transfer.ReportGap ν T A H S ε

private theorem length_bounds {a : ℝ} {K : ℕ} (ha : 0 < a) (hR : 0 < R) (hb : a ≤ R / 2)
    (hK : 1 ≤ K) :
    (K : ℝ) * (R / (2 * K) / a) ≤ radius R a ∧
    (radius R a : ℝ) ≤ 2 * K * (R / (2 * K) / a) := by
  have hk : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
  constructor <;> apply (mul_le_mul_iff_right₀ ha).mp
  · rw [mul_left_comm, mul_div_cancel₀ _ ha.ne']
    rw [show (K : ℝ) * (R / (2 * K)) = R / 2 by field_simp]
    linarith [(scaled_radius ha hR).1]
  rw [mul_left_comm a, mul_div_cancel₀ _ ha.ne', mul_div_cancel₀ _ (by positivity)]
  exact (scaled_radius ha hR).2

private theorem physical_support {h d : ℝ} (hh : 0 < h) (hw : h ≤ d / 4)
    (k : ↥(tileSet (band_bounded r R d) hh)) :
    {x | translationSite h x = k.val} ⊆ Metric.ball 0 R := by
  obtain ⟨x, hx, he⟩ := (mem_tileSet (band_bounded r R d) hh).mp k.property
  intro y hy
  change translationSite h y = k.val at hy
  have hd : dist y x ≤ h := by
    apply (dist_pi_le_iff hh.le).mpr
    intro i
    have ha := Int.floor_eq_iff.mp (congrFun he i : ⌊x i / h⌋ = k.val i)
    have hb := Int.floor_eq_iff.mp (congrFun hy i : ⌊y i / h⌋ = k.val i)
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith only [(le_div_iff₀' hh).mp ha.1, (div_lt_iff₀' hh).mp ha.2,
      (le_div_iff₀' hh).mp hb.1, (div_lt_iff₀' hh).mp hb.2]
  rw [Metric.mem_ball, dist_zero_right]
  have hn := (le_abs_self _).trans ((abs_norm_sub_norm_le y x).trans
    ((dist_eq_norm _ _).symm.le.trans hd))
  linarith only [hn, hx.2, hw, hh]

theorem exists_across (ν : CriticalState) (p : NormalizationTest) (μ : FieldLaw)
    [NeBot (atField ν p μ)] (hr : 0 < r) (hs : r < R) (he : 0 < ε) :
    ∃ (I : Type) (_ : Fintype I) (W : TemperedField → EuclideanSpace ℝ I),
      Continuous W ∧ WindowVector R W ∧ ∀ᶠ a in atField ν p μ, Across ν p r R ε a W := by
  have hR := hr.trans hs
  let d := (R - r) / 5
  have hd : 0 < d := div_pos (sub_pos.mpr hs) (by norm_num)
  obtain ⟨k, hk, hratio⟩ := exists_ratio hR hd
  obtain ⟨K, δ, R₀, hK, hδ, hR₀, hsep⟩ := Transfer.exists_volume_separator.{0} ν k hk
    (show (1 : ℝ) ≤ 27 by norm_num) he
  let ρ := R / (2 * K)
  have hρ : 0 < ρ := by
    have : 0 < (K : ℝ) := Nat.cast_pos.mpr hK
    unfold ρ
    positivity
  let h := min (d / 4) (δ * (R / 2))
  have hh : 0 < h := by unfold h; positivity
  let T := tileSet (band_bounded r R d) hh
  obtain ⟨D, hD⟩ := exists_kernel_atField (ν := ν) (p := p) (μ := μ)
  obtain ⟨W, hW, hreg, hclose⟩ := exists_smooth_tiles ν p hD T hh hρ he
    (physical_support (r := r) (R := R) (d := d) hh (min_le_left _ _))
  refine ⟨↥T, inferInstance, W, hW, hreg, ?_⟩
  have hs₀ : ∀ᶠ a in atField ν p μ, ∀ ha : 0 < a, Function.Surjective (tileLabel T ha hh) := by
    refine eventually_atField fun b hb => ?_
    filter_upwards [tileLabel_surjective T hb.1 hh] with n hn _
    exact hn
  have hR' : Tendsto (fun a => (radius R a : ℝ)) (𝓝[>] 0) atTop :=
    tendsto_natCast_atTop_atTop.comp (radius_diverges hR)
  have hsmall : ∀ᶠ a in 𝓝[>] (0 : ℝ), a ≤ d / 4 ∧ a ≤ R / 2 :=
    eventually_nhdsWithin_of_eventually_nhds ((ge_mem_nhds (by positivity : 0 < d / 4)
      : ∀ᶠ a in 𝓝 (0 : ℝ), a ≤ d / 4).and (ge_mem_nhds (half_pos hR)))
  filter_upwards [atField_pos, hratio.filter_mono inf_le_left, hclose, hs₀,
    hsmall.filter_mono inf_le_left, (hR'.eventually (eventually_ge_atTop R₀)).filter_mono inf_le_left]
    with a ha hratio' hclose' hsur hb hbig
  have hu : sensed T a h ⊆ zone r R a := band_inside ha hr hR hh (min_le_left _ _)
  obtain ⟨hw, he'⟩ := hclose' ha
  refine ⟨hw.mono hu, tileSignal ν T ha hh (ρ / a),
    (reads_tileSignal ν T ha hh (ρ / a)).mono hu, he', ?_⟩
  have hroom := radius_room ha hr hd (R := R) (by unfold d; linarith) (by linarith [hb.1])
  have hcard := card_le (hR₀.trans hbig) (hu.trans Finset.sdiff_subset)
  have hres : h ≤ δ * (a * radius R a) := (min_le_right _ _).trans
    (mul_le_mul_of_nonneg_left (by linarith [(scaled_radius ha hR).1, hb.2]) hδ.le)
  obtain ⟨hlo, hhi⟩ := length_bounds ha hR hb.2 hK
  have H := hsep 0 _ _ _ hbig hroom hratio' _ hlo hhi
    (fun j : ↥(sensed T a h) => j.val) Subtype.val_injective hcard
    (fun j hl hu' => ⟨⟨j, band_covers ha hr hR hd hb.1 hh
      (by simpa only [sub_zero] using hl) (by simpa only [sub_zero] using hu')⟩, rfl⟩)
    _ (hsur ha) (tile_resolution ha hh hres T)
  intro A B U hi ho hA hB hU
  exact H A B U (fun i h₁ => by simpa only [sub_zero] using mem_core.mp (hi h₁))
    (fun j h₁ => by simpa only [sub_zero] using ho j h₁) hA hB (fun j => hU (hu j.property))

end UniqueCFT.Report.Annulus
end
