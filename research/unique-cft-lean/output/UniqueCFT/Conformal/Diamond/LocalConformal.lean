module

public import UniqueCFT.Conformal.Diamond.UnitScale
public import UniqueCFT.Conformal.Domain.GNS
import UniqueCFT.Lattice.TwoPoint.Dimension

/-! The conformal conclusion from the actual time evolution, magnetic
realization, covariant local algebras and the common-domain measurements.
One joint finite graph approximation replaces every small-window input. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Diamond

open QFTInfra.Foundation QFTInfra.WightmanAxiom
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Filter

variable {μ : FieldLaw} {R : WightmanFamily 2} {Δ : ℝ}
    {hR : IsWightmanReconstruction μ R} {hs : IsScaleCovariant μ Δ}
    {M : ℝ → ModularAction (GNS.space R)} {p : Profile} {L : ℝ}
    {A : RealTest → GNS.space R → GNS.space R}
    {H : GNS.space R → GNS.space R} {D : Set (GNS.space R)}

/-- A fixed test suffices for all real-time vacuum products. -/
theorem UnitCondition.realTimeWard (h : UnitCondition hR hs M p L)
    (ho : OrbitScale hR hs M) (hd : GNSDomain R A M H D) (hΔ : Δ < 1) :
    RealTimeWard Δ R.W := by
  obtain ⟨u, c, horbit, hw⟩ := h.windows ho
  apply realTimeWard_of_windows (E := GNS.space R) hΔ
  intro n f hf g hg
  have hc (i : Fin n) := (localTest_of_variation (hf i) (hg i)).2
  refine ⟨gnsProduct hd.acts f g, ?_⟩
  filter_upwards [hd.wordDomain hf hc, hd.group, eventually_gt_atTop (0 : ℝ)] with r hD hm hr
  refine ⟨M r, H, D, hD, hm, fun i => ⟨u, c, hw r hr, ?_⟩⟩
  have hv := horbit.covariance.windowLimits (hf i) (hg i)
  rw [gnsTest_zero R (hf i), gnsTest_time R (hf i), gnsTest_zero R (hc i)] at hv
  change WindowLimits u Δ (f i) (A (f i) (GNS.vacuum R)) (A (timeTest (f i)) (GNS.vacuum R))
    (A (g i) (GNS.vacuum R))
  rw [GNS.vacuum, hd.acts, hd.acts, hd.acts]
  exact hv

variable {S : Domain.Heat (GNS.timeGroup R time)}
    {N : ℝ → Domain.LocalAlgebra (GNS.vacuum R)}
    {d : CommonDomain hR hs (fun r => (N r).action)}
    {ν : CriticalState} {q : NormalizationTest} {a : ℕ → ℝ} {K : CorrelationKernel}

/-- The scale-covariant tangent has the desired Möbius action on its
own separated moments, provided the local and common-domain hypotheses
hold for this very reconstruction. -/
theorem CommonDomain.Approximates.conformal (h : d.Approximates p)
    (ha : AlgebraScale hR hs N) (hl : Domain.LocalInput S A N)
    (hK : RepresentsSeparatedMoments μ K) (hμ : IsSubsequentialScalingLimit ν q a μ) :
    IsConformallyCovariant Δ K := by
  have hΔ := (TwoPoint.dimension_bounds hμ hs hK).2
  have hw := h.unitCondition fun r _ => (N r).group
  exact (hw.realTimeWard ha.orbitScale hl.gnsDomain (by linarith)).conformal hR hK hμ hs

end UniqueCFT.Diamond
end
