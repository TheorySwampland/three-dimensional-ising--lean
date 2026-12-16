module

public import UniqueCFT.Conformal.ObservationBoundRangeSite
public import UniqueCFT.Conformal.ObservationBoundRangePair
public import UniqueCFT.Lattice.ExternalField.Window
import NonGaussianQFT.Grid.Limit
import IsingI.Auxiliary

/-!
Uniform screening on the actual dyadic observation grid. The coefficient
is independent of the position, observation geometry and deterministic
mask. The two model labels can be chosen independently. The microscopic
grid is fixed before exhausting the ambient free box.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid

open MeasureTheory Filter QFTInfra.Foundation QFTModel.Ising3D Sampling Tiling Deformation
open QFTModel.Ising3D.QuantumFieldTheory
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
    {c : G.CellIndex} {x : Space}

open ConstructiveQFT.Model.Ising3D.ScalingLimit (eventually_subset_box)

theorem Report.windowBand (e : G.Report) {n : ℕ} {t : ℝ} (hg : G.ChartBounds)
    (hb : G.BandScale n c) (hlo : 1/2 ≤ Δ) (hhi : Δ ≤ 3/2)
    (ht : t / 2 ≤ doseFactor ν p Δ (G.chartWidth c) (G.m n : ℝ)⁻¹ ∧
      doseFactor ν p Δ (G.chartWidth c) (G.m n : ℝ)⁻¹ ≤ 2 * t)
    (hc : c.val ∉ frozen G.N G.M G.K) (A : Finset G.CellIndex) (j k : Fin 3)
    (D U : Finset Site) :
    Mixing.WindowBand ν (G.bandOrigin n c j) (G.bandWidth n c) (G.bandLength n c) t
      (e.family n).span.subtypeₗᵢ (boxArray D (e.site n j)) (boxArray U (e.maskedSite n A k)) := by
  have hv := e.boxArray_vectors n j D
  have hw := e.boxArray_masked_vectors n A k U
  have hm : 0 < (G.m n : ℝ) := Nat.cast_pos.mpr (G.positive n)
  have h₁ : ∀ x, G.dose x ≠ 0 → ‖x‖ ≤ s.L := fun _ hx => ChartBounds.norm_le_of_dose hx
  have h₂ : ∀ x, ((gridMask G.N G.M G.K).region A).indicator G.dose x ≠ 0 → ‖x‖ ≤ s.L :=
    fun x hx => h₁ x (fun he => hx (Set.indicator_apply_eq_zero.mpr fun _ => he))
  exact ⟨hv.spatialCells, hw.spatialCells,
    hv.spatialRange_scaled hw hm hm (G.chartWidth_pos c) s.L_pos.le (hg.signed_small j)
      (hg.signed_small k) h₁ h₂,
    hw.spatialRange_scaled hv hm hm (G.chartWidth_pos c) s.L_pos.le (hg.signed_small k)
      (hg.signed_small j) h₂ h₁,
    e.band_model_upper hg hb hlo hhi ht.2 j D,
    e.band_input_upper hg hb hlo hhi ht.2 j k A D U,
    e.band_model_lower hg hb hlo hhi ht.1 hc j D⟩

/-- Uniform bound on every sufficiently fine realization and every
ambient domain containing the entire band. -/
theorem exists_domain_decay {a : ℕ → ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hlo : 1/2 ≤ Δ) (hhi : Δ ≤ 3/2) {N : ℝ} (hN : 0 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : RealTest} {s : Scale} (G : AlignedGrid ν p μ Δ f s),
      G.ChartBounds → 512 ≤ s.M → ∀ (e : G.Report) (c : G.CellIndex),
      c.val ∉ frozen G.N G.M G.K → ∀ᶠ n in atTop,
        ∀ (A : Finset G.CellIndex) (j k : Fin 3) (D U : Finset Site),
          ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid.translate (G.bandOrigin n c j) (QFTModel.Ising3D.box (5 * G.bandWidth n c)) ⊆ D →
          (∫ g, Mixing.bandCost D (G.bandOrigin n c j) (G.bandWidth n c) (5 * G.bandWidth n c) g
            ∂Gibbs.arrayFieldLaw (boxArray D (e.site n j)) (boxArray U (e.maskedSite n A k))) ≤
              C * s.M ^ (-N) := by
  obtain ⟨K, hK⟩ := EuclideanField.subsequential_limit_has_correlation_kernel ν p _ μ hμ
  obtain ⟨l, C, _, hC, h⟩ := Mixing.exists_window_band_decay ν (TwoPoint.radial_pos hμ hK zero_lt_one) hN
  refine ⟨C, hC, ?_⟩
  intro f s G hg hM e c hc
  filter_upwards [G.eventually_bandScale c hM,
    (G.tendsto_bandLength c).eventually (eventually_ge_atTop (l : ℝ)),
    eventually_doseFactor G.limit hs hK (G.chartWidth_pos c)] with n hb hl ht
  intro A j k D U hd
  exact h D U _ _ _ _ hl hb.length_le s.M_pos hb.ratio hd
    (e.windowBand hg hb hlo hhi ht hc A j k D U)

/-- The box version, in the order of limits used for the finite Gibbs
likelihood comparison. -/
theorem exists_band_decay {a : ℕ → ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ)
    (hs : IsScaleCovariant μ Δ) (hlo : 1/2 ≤ Δ) (hhi : Δ ≤ 3/2) {N : ℝ} (hN : 0 ≤ N) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : RealTest} {s : Scale} (G : AlignedGrid ν p μ Δ f s),
      G.ChartBounds → 512 ≤ s.M → ∀ (e : G.Report) (c : G.CellIndex),
      c.val ∉ frozen G.N G.M G.K → ∀ (A : Finset G.CellIndex) (j k : Fin 3),
        ∀ᶠ n in atTop, ∀ᶠ R : ℕ in atTop,
          (∫ g, Mixing.bandCost (QFTModel.Ising3D.box R) (G.bandOrigin n c j)
            (G.bandWidth n c) (5 * G.bandWidth n c) g
            ∂Gibbs.arrayFieldLaw (boxArray (QFTModel.Ising3D.box R) (e.site n j))
              (boxArray (QFTModel.Ising3D.box R) (e.maskedSite n A k))) ≤
              C * s.M ^ (-N) := by
  obtain ⟨C, hC, h⟩ := exists_domain_decay hμ hs hlo hhi hN
  refine ⟨C, hC, ?_⟩
  intro f s G hg hM e c hc A j k
  filter_upwards [h G hg hM e c hc] with n hn
  filter_upwards [eventually_subset_box
    (ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid.translate (G.bandOrigin n c j) (QFTModel.Ising3D.box (5 * G.bandWidth n c)))] with R hR
  exact hn A j k _ _ hR

end UniqueCFT.Observation.Spin.AlignedGrid
end
