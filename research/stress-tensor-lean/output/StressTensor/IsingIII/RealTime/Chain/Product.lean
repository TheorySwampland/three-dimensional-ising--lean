module

public import StressTensor.IsingIII.RealTime.Segment

/-! Composition across a separating Euclidean plane. Conditional
independence identifies the middle Hilbert-space contraction with
multiplication on one and the same sample. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime.Chain

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Radial (Ambient localSpace localSpace_mono)
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le

variable {η : FieldLaw} {F G : Ambient η}

theorem packet_cap (hF : Joint.Capped (μ := η) F) (hG : Joint.Capped (μ := η) G) :
    Joint.Capped (μ := η) (Joint.Probe.packet (μ := η) F G) := by
  refine ⟨hF.choose * hG.choose, ?_⟩
  filter_upwards [Joint.Probe.packet_ae hF G, hF.choose_spec, hG.choose_spec] with ω h hf hg
  rw [h, abs_mul]
  exact mul_le_mul hf hg (abs_nonneg _) ((abs_nonneg _).trans hf)

theorem multiplier_packet (hF : Joint.Capped (μ := η) F) (hG : Joint.Capped (μ := η) G)
    (Y : Bulk η) :
    multiplier (packet_cap hF hG) Y = multiplier hF (multiplier hG Y) := by
  apply Lp.ext
  filter_upwards [multiplier_ae (packet_cap hF hG) Y, multiplier_ae hF (multiplier hG Y),
    multiplier_ae hG Y, Joint.Probe.packet_ae hF G] with ω h h₁ h₂ h₃
  rw [h, h₁, h₂, h₃, Complex.ofReal_mul, mul_assoc]

variable {ν : CriticalState} {μ : FieldLaw} {R : WightmanFamily 2}
    {p : NormalizationTest} {a : ℕ → ℝ} (M : Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    {f g : Ambient (Probe.law μ p)} {l s r : ℝ}

/-- A future reading can be replaced by the vector determined by all
its pairings with the time slice, against any past reading. -/
theorem contract {X Y : Bulk (Probe.law μ p)} {z : GNS.space R}
    (hx : X ∈ record (Probe.law μ p) (below s))
    (hy : Y ∈ record (Probe.law μ p) (above s))
    (he : ∀ v, ⟪v, z⟫_ℂ = ⟪M.receiveIso hμ s v, Y⟫_ℂ) :
    ⟪X, M.receiveIso hμ s z⟫_ℂ = ⟪X, Y⟫_ℂ := by
  have hz : M.identification hμ z =
      (Wick.plane (Probe.law μ p)).orthogonalProjectionOnto (Wick.sampleShift hμ (-s) Y) := by
    apply ext_inner_left ℂ
    intro u
    obtain ⟨v, rfl⟩ := (M.identification hμ).surjective u
    rw [LinearIsometryEquiv.inner_map_map, he,
      separate_at hμ (receive_below M hμ s v) hy, compress_left M hμ le_rfl,
      sub_self, (timeHeat R).zero]
  rw [separate_at hμ hx (receive_above M hμ s z), separate_at hμ hx hy,
    compress_right M hμ le_rfl, sub_self, (timeHeat R).zero, hz]

theorem segment_mul (hf : Joint.Capped (μ := Probe.law μ p) f)
    (hg : Joint.Capped (μ := Probe.law μ p) g) (hl : l ≤ s) (hr : s ≤ r)
    (hfl : f ∈ localSpace (Probe.law μ p) (below s))
    (hgr : g ∈ localSpace (Probe.law μ p) (above s)) :
    segment M hμ hf l s * segment M hμ hg s r =
      segment M hμ (packet_cap hf hg) l r := by
  refine ContinuousLinearMap.ext fun y => ext_inner_left ℂ fun x => ?_
  rw [mul_apply_eq_comp, segment_inner, segment_inner, multiplier_packet hf hg,
    ← multiplier_symmetric, ← multiplier_symmetric]
  exact contract M hμ (multiplier_local hf hfl (receive_left M hμ hl x))
    (multiplier_local hg hgr (receive_right M hμ hr y)) (fun v => segment_inner M hμ hg s r v y)

theorem receive_vacuum (s : ℝ) :
    M.receiveIso hμ s (GNS.vacuum R) =ᵐ[(Probe.law μ p).toMeasure] fun _ => (1 : ℂ) := by
  rw [M.receiveIso_apply, M.identification_vacuum]
  refine (Wick.Locality.sample_ae hμ s _).trans ?_
  exact (Wick.Locality.tick_preserving hμ s).quasiMeasurePreserving.ae_eq_comp
    (Entropy.Planar.vacuum_ae _ _)

theorem segment_vacuum (hf : Joint.Capped (μ := Probe.law μ p) f) (l r : ℝ) :
    ⟪GNS.vacuum R, segment M hμ hf l r (GNS.vacuum R)⟫_ℂ =
      ((∫ ω, f ω ∂(Probe.law μ p).toMeasure : ℝ) : ℂ) := by
  rw [segment_integral, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [receive_vacuum M hμ l, receive_vacuum M hμ r] with ω h₁ h₂
  simp only [h₁, h₂, map_one, one_mul, mul_one]

end StressTensor.IsingIII.RealTime.Chain
end
