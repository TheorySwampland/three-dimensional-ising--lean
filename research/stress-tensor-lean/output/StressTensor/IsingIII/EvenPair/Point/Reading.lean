module

public import StressTensor.IsingIII.EvenPair.Point.Basic
import StressTensor.IsingIII.Generation.Readout.Integral.Product

/-! # Two planes in the same Euclidean law

A pair of vacuum products at heat times s and t tests four real
readings with separation s + t. The law is the one used in the actual
plane identification. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Point

open Filter MeasureTheory UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic
open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology InnerProductSpace

attribute [local instance] Wick.plane_le

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ}
    (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    (F : Plane.Profile)

def reading (t : ℝ) (u : Plane.trials) : Lp ℝ 2 (Probe.law μ p).toMeasure :=
  Coupling.shiftLp hμ (timeShiftVec 2 t) (F.limit hμ u)

theorem reading_ae (t : ℝ) (u : Plane.trials) :
    reading hμ F t u =ᵐ[(Probe.law μ p).toMeasure]
      (F.limit hμ u) ∘ Coupling.shift (timeShiftVec 2 t) :=
  Lp.coeFn_compMeasurePreserving (F.limit hμ u) (Coupling.shift_preserving hμ _)

theorem receive_pair (t : ℝ) (u v : Plane.trials) :
    M.receiveIso hμ t (pair M hμ F u v) =ᵐ[(Probe.law μ p).toMeasure]
      fun ω => ((reading hμ F t u ω * reading hμ F t v ω : ℝ) : ℂ) := by
  have he := Generation.Readout.Integral.pair_ae M hμ
    (pair_first M hμ F v) (pair_second M hμ F u v)
  have hs := Coupling.shift_preserving hμ (timeShiftVec 2 t)
  have ht := (Lp.coeFn_compMeasurePreserving (M.receiveIso hμ 0 (pair M hμ F u v)) hs).trans
    (hs.quasiMeasurePreserving.ae_eq_comp he)
  have hshift : Wick.sampleShift hμ t (M.receiveIso hμ 0 (pair M hμ F u v)) =
      M.receiveIso hμ t (pair M hμ F u v) := by
    rw [RealTime.shift_receive, add_zero]
  rw [← hshift]
  refine ht.trans ?_
  filter_upwards [reading_ae hμ F t u, reading_ae hμ F t v] with ω hu hv
  rw [hu, hv]
  rfl

private theorem heat_receive {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (x y : GNS.space R) :
    ⟪(timeHeat R).T s x, (timeHeat R).T t y⟫_ℂ =
      ⟪M.receiveIso hμ 0 x, M.receiveIso hμ (s + t) y⟫_ℂ := by
  have he (v w : GNS.space R) :
      ⟪(timeHeat R).T s v,w⟫_ℂ = ⟪v,(timeHeat R).T s w⟫_ℂ :=
    heat_inner (positiveSpectrum R Diamond.time time_future) hs v w
  rw [he, ← (timeHeat R).add s t hs ht, RealTime.shorten_right M hμ (add_nonneg hs ht)
    (RealTime.receive_below M hμ 0 x), sub_zero, LinearIsometry.inner_map_map]

theorem inner_heat_pair {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t) (u v w z : Plane.trials) :
    ⟪(timeHeat R).T s (pair M hμ F u v), (timeHeat R).T t (pair M hμ F w z)⟫_ℂ =
      ((∫ ω, reading hμ F 0 u ω * reading hμ F 0 v ω *
        (reading hμ F (s + t) w ω * reading hμ F (s + t) z ω)
          ∂(Probe.law μ p).toMeasure : ℝ) : ℂ) := by
  rw [heat_receive M hμ hs ht, MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [receive_pair M hμ F 0 u v, receive_pair M hμ F (s + t) w z] with ω hl hr
  rw [hl, hr, RCLike.inner_apply, Complex.conj_ofReal]
  exact (mul_comm _ _).trans (Complex.ofReal_mul _ _).symm

theorem vacuum_heat_pair {t : ℝ} (ht : 0 ≤ t) (u v : Plane.trials) :
    ⟪GNS.vacuum R, (timeHeat R).T t (pair M hμ F u v)⟫_ℂ =
      ((∫ ω, reading hμ F 0 u ω * reading hμ F 0 v ω ∂(Probe.law μ p).toMeasure : ℝ) : ℂ) := by
  have he : ⟪(timeHeat R).T t (GNS.vacuum R), pair M hμ F u v⟫_ℂ =
      ⟪GNS.vacuum R, (timeHeat R).T t (pair M hμ F u v)⟫_ℂ :=
    heat_inner (positiveSpectrum R Diamond.time time_future) ht _ _
  have hv : (timeHeat R).T t (GNS.vacuum R) = GNS.vacuum R :=
    heat_vacuum R Diamond.time time_future ht
  rw [← he, hv, ← (M.receiveIso hμ 0).inner_map_map, MeasureTheory.L2.inner_def,
    ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [RealTime.Chain.receive_vacuum M hμ 0, receive_pair M hμ F 0 u v]
    with ω h₀ hp
  rw [h₀, hp, RCLike.inner_apply, map_one, mul_one]

end StressTensor.IsingIII.EvenPair.Point
end
