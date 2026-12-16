module

public import UniqueCFT.Conformal.ObservationBoundSignalChartDose
import Mathlib.Tactic.Positivity

/-! The five centered profiles, the three restricted global profiles
and the masked input are bounded signal families in the same chart. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds

open MeasureTheory ProbabilityTheory Filter QFTModel.Ising3D Tiling

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
  {Δ : ℝ} {f : RealTest} {s : Scale} {G : AlignedGrid ν p μ Δ f s}
  (hg : G.ChartBounds)

theorem local_boundedFamily (c : G.CellIndex) (j : Fin 5) :
    BoundedFamily atTop ν (fun n => hg.localSite n c j) := by
  obtain ⟨K, hK, hw⟩ := hg.chart_weight_bound c j
  obtain ⟨C, hC, hn⟩ := G.eventually_axial
  have hL := s.L_pos
  refine ⟨2 * (1 + 3 * s.L), 8 * K * C, by positivity, by positivity, ?_⟩
  filter_upwards [hn] with n hn'
  exact ⟨(G.m n : ℝ), by exact_mod_cast G.positive n, (hg.local_fibers n c j).orthogonal,
    hg.local_site_distance n c j, hg.local_site_dose n c j hK hw hC hn'⟩

theorem masked_local_boundedFamily (c : G.CellIndex) (S : Finset G.CellIndex) (j : Fin 5) :
    BoundedFamily atTop ν (fun n => (hg.local_stable n c S).signal (hg.localSite n c j)) := by
  obtain ⟨L, d, hL, hd, h⟩ := hg.local_boundedFamily c j
  refine ⟨L, d, hL, hd, ?_⟩
  filter_upwards [h] with n hn
  obtain ⟨R, hR, hb⟩ := hn
  exact ⟨R, hR, (hg.local_fibers n c j).bounded_mask hb (hg.local_stable n c S)⟩

theorem restricted_boundedFamily (c : G.CellIndex) (j : Fin 3) :
    BoundedFamily atTop ν (fun n => hg.restrictedSite n c j) := by
  obtain ⟨L, d, hL, hd, h⟩ := G.basic.boundedFamily (fun _ => j)
  refine ⟨L, d, hL, hd, ?_⟩
  filter_upwards [h] with n hn
  obtain ⟨R, hR, hb⟩ := hn
  refine ⟨R, hR, (hg.restricted_fibers n c j).bounded_of_restrict hb ?_⟩
  intro i
  exact (hg.restrictedSite_ae n c j i).trans
    (EventuallyEq.symm (ae_restrict_of_ae (G.basic.signalVectors n j i)))

theorem masked_restricted_boundedFamily (c : G.CellIndex) (S : Finset G.CellIndex) (j : Fin 3) :
    BoundedFamily atTop ν (fun n => (hg.local_stable n c S).signal (hg.restrictedSite n c j)) := by
  obtain ⟨L, d, hL, hd, h⟩ := hg.restricted_boundedFamily c j
  refine ⟨L, d, hL, hd, ?_⟩
  filter_upwards [h] with n hn
  obtain ⟨R, hR, hb⟩ := hn
  exact ⟨R, hR, (hg.restricted_fibers n c j).bounded_mask hb (hg.local_stable n c S)⟩

theorem localMaskedDensity_eq (n : ℕ) (c : G.CellIndex) (S : Finset G.CellIndex) :
    hg.localMaskedDensity n c S = Mixture.density (mass ν (G.sites n))
      (Signal.linear ((hg.local_stable n c S).signal (hg.localSite n c 0)) value) := by
  unfold localMaskedDensity localSignal
  rw [StableMask.signal_linear]

theorem localMasked_second (c : G.CellIndex) (S : Finset G.CellIndex) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ n in atTop,
      RpowBound (stdGaussian (hg.localSpace n c)) (hg.localMaskedDensity n c S) 2 K := by
  obtain ⟨K, hK, h⟩ := (hg.masked_local_boundedFamily c S 0).second
  exact ⟨K, hK, h.mono fun n hn => by rw [hg.localMaskedDensity_eq]; exact hn⟩

end UniqueCFT.Observation.Spin.AlignedGrid.ChartBounds
end
