module

public import UniqueCFT.Model.Strip
public import UniqueCFT.Lattice.Strip.Lower.Canonical
public import UniqueCFT.Entropy.Strip.Lower.Shape

/-!
# A canonical strip rate from fixed positive-distance comparisons

The finite-window data need not come with an infinite-volume strip
formula. The formula, the width regularity and the identification with
a square limit all follow from the same two lattice comparisons.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Filter Set
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {i : FieldLaw → ℝ → ℝ} {w : ℝ} {J : FieldLaw → ℝ → ℝ → ℝ → ℝ}

theorem ReadsRectangles.canonical (h : ReadsRectangles ν p J) :
    HasStripReading ν p (fun η => canonicalRate (J η)) := by
  intro a μ ht w hw
  exact planeStrip_canonical ν (inverse_mesh_atTop ht.1) tendsto_const_nhds hw (h ht)

theorem ReadsRectangles.square (h : ReadsRectangles ν p J)
    (hm : μ ∈ magneticLimitSet ν p) (hw : 0 < w) :
    Tendsto (fun L : ℝ => J μ L L w / L) atTop (𝓝 (canonicalRate (J μ) w)) := by
  obtain ⟨a, ht⟩ := hm
  exact planeStrip_square ν (inverse_mesh_atTop ht.1) hw (h ht)

theorem HasStripReading.convex (h : HasStripReading ν p i)
    (hm : μ ∈ magneticLimitSet ν p) : ConvexOn ℝ (Ioi 0) (i μ) := by
  obtain ⟨a, ht⟩ := hm
  exact (planeStripEntropy ν).convex_reading (inverse_mesh_atTop ht.1) (fun _ hw => h ht hw)

theorem HasStripReading.antitone (h : HasStripReading ν p i)
    (hm : μ ∈ magneticLimitSet ν p) : AntitoneOn (i μ) (Ioi 0) := by
  obtain ⟨a, ht⟩ := hm
  exact (planeStripEntropy ν).antitone_reading (inverse_mesh_atTop ht.1) (fun _ hw => h ht hw)

/-- Simultaneous perturbations of the field law and the positive width. -/
theorem HasStripReading.tendsto (h : HasStripReading ν p i)
    {ι : Type*} {l : Filter ι} {u : ι → FieldLaw} {r : ι → ℝ}
    (hm : μ ∈ magneticLimitSet ν p) (hu : Tendsto u l (𝓝 μ))
    (hu' : ∀ᶠ n in l, u n ∈ magneticLimitSet ν p)
    (hr : Tendsto r l (𝓝 w)) (hw : 0 < w) :
    Tendsto (fun j => i (u j) (r j)) l (𝓝 (i μ w)) := by
  obtain ⟨C, d, hC, hd, hdom⟩ := exists_planeRectangleDomination ν
  have ht : Tendsto (fun j => i (u j) w) l (𝓝 (i μ w)) :=
    (h.continuous hw μ hm).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hu, hu'⟩)
  apply ht.congr_dist
  have hv := (hr.const_sub w).abs.const_mul (4*C/(w/2)^2)
  rw [sub_self, abs_zero, mul_zero] at hv
  refine squeeze_zero' (Eventually.of_forall fun _ => dist_nonneg) ?_ hv
  filter_upwards [hu', hr.eventually_const_lt (half_lt_self hw)] with n hn hr'
  obtain ⟨a, ht'⟩ := hn
  rw [Real.dist_eq]
  exact (planeStripEntropy ν).reading_stability (planeBufferedExterior ν hC.le hd hdom)
    (planeSeparatedStrips ν hd hdom) (inverse_mesh_atTop ht'.1) (fun _ hx => h ht' hx)
    (half_pos hw) (half_le_self hw.le) hr'.le

theorem HasStripReading.continuous_pair (h : HasStripReading ν p i) :
    ContinuousOn (fun z : FieldLaw × ℝ => i z.1 z.2) (magneticLimitSet ν p ×ˢ Ioi 0) := by
  intro z hz
  have hl : Tendsto id (𝓝[magneticLimitSet ν p ×ˢ Ioi 0] z) (𝓝 z) := nhdsWithin_le_nhds
  exact h.tendsto hz.1 ((continuous_fst.tendsto z).comp hl)
    (eventually_mem_nhdsWithin.mono fun _ hs => hs.1) ((continuous_snd.tendsto z).comp hl) hz.2

end UniqueCFT
end
