module

public import UniqueCFT.Conformal.Magnetic.HeatPoint
public import UniqueCFT.Conformal.Spectrum.Path

/-! Keep half of the available time as a smoothing step. The heated
point is then in every directional generator domain, and convergence
of the approximating windows holds in each graph norm. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond.Domain.Magnetic.Plane

open Filter Set QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory GNS.Spectrum
open scoped Topology

variable (P : Profile) {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ}
    {μ : FieldLaw} {K : CorrelationKernel} {R : WightmanFamily 2}
    (hμ : IsSubsequentialScalingLimit ν q a μ) (hK : RepresentsSeparatedMoments μ K)
    (hR : IsWightmanReconstruction μ R) {t : ℝ}

theorem heatPoint_mem (ht : 0 < t) (v : Point 2) :
    heatPoint P hμ hK hR t ∈ (GNS.timeGroup R v).generatorDomain := by
  have hh := half_pos ht
  rw [← add_halves t, heatPoint_add P hμ hK hR hh.le hh]
  exact timeHeat_mem R v hh _

theorem heatPoint_energy_limit (ht : 0 < t) (v : Point 2)
    {ι : Type*} {l : Filter ι} {r : ι → ℝ} {u : ι → trials}
    (hu : ∀ i, UnitTrial (u i) (r i)) (hr : Tendsto r l (𝓝 0)) :
    Tendsto (fun i => energy (GNS.timeGroup R v)
      ((timeHeat R).T t (magneticVector P hμ hK hR (u i)))) l
      (𝓝 (energy (GNS.timeGroup R v) (heatPoint P hμ hK hR t))) := by
  have hh := half_pos ht
  rw [← add_halves t, heatPoint_add P hμ hK hR hh.le hh]
  simp_rw [(timeHeat R).add _ _ hh.le hh.le]
  exact ((timeHeat_continuous R v hh).tendsto _).comp (heatPoint_limit P hμ hK hR hh hu hr)

theorem heatPoint_derivative (ht : 0 < t) :
    HasDerivAt (heatPoint P hμ hK hR)
      (-energy (GNS.timeGroup R time) (heatPoint P hμ hK hR t)) t := by
  have hh := half_pos ht
  have hp : 0 < t - t/2 := sub_pos.mpr (half_lt_self ht)
  let x := heatPoint P hμ hK hR (t/2)
  have hx : x ∈ (GNS.timeGroup R time).generatorDomain := heatPoint_mem P hμ hK hR hh _
  have he : energy (GNS.timeGroup R time) ((timeHeat R).T (t-t/2) x) =
      (timeHeat R).T (t-t/2) (energy (GNS.timeGroup R time) x) :=
    (heat_preserves_energy (positiveSpectrum R time time_future) hp.le hx).2
  have hd := ((timeHeat R).derivative x hx _ (mem_Ici.mpr hp.le)).hasDerivAt (Ici_mem_nhds hp)
  have hd' := hd.scomp t ((hasDerivAt_id' t).sub_const (t/2))
  rw [one_smul, ← he] at hd'
  have heq (s : ℝ) (hs : t/2 < s) :
      heatPoint P hμ hK hR s = (timeHeat R).T (s-t/2) x :=
    (congrArg (heatPoint P hμ hK hR) (sub_add_cancel s (t/2)).symm).trans
      (heatPoint_add P hμ hK hR (sub_pos.mpr hs).le hh)
  rw [heq t (half_lt_self ht)]
  exact hd'.congr_of_eventuallyEq ((lt_mem_nhds (half_lt_self ht)).mono heq)

end UniqueCFT.Diamond.Domain.Magnetic.Plane
end
