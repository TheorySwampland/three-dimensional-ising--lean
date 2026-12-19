module

public import StressTensor.IsingIII.EvenPair.Decay.Level
public import StressTensor.IsingIII.EvenPair.Finite.Basic
import StressTensor.IsingIII.RadialSpin.Odd.Bind.Action
import UniqueCFT.Lattice.Strip.Window.Interior.Proxy
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A normalized wave can be tested by its translated bulk reading.
For a pair, the two readings have the same quarter-radius for all
sufficiently small positive times. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.EvenPair.Decay

open Filter MeasureTheory UniqueCFT UniqueCFT.Radial UniqueCFT.Coupling
open QFTInfra.Foundation QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped Topology RealInnerProductSpace

open QFTInfra.WightmanAxiom (WightmanFamily)
open UniqueCFT.Diamond.Domain.Magnetic
open UniqueCFT.Entropy.Kosaki (complexVector)
open Joint.Probe (packet packet_ae packet_local)
open RadialSpin.Odd (packet_pull insert_bounded)
open StressTensor.IsingIII.EvenPair.Finite (Decays)
open scoped InnerProductSpace

theorem packet_smul {μ : FieldLaw} {F : Ambient μ} (h : Bounded F)
    (G : Ambient μ) (c : ℝ) :
    packet (μ := μ) (c • F) (c • G) = (c*c) • packet (μ := μ) F G := by
  apply Lp.ext
  filter_upwards [packet_ae (μ := μ) (F := c • F) (h.smul c) (c • G),
    Lp.coeFn_smul c F, Lp.coeFn_smul c G, Lp.coeFn_smul (c*c) (packet (μ := μ) F G),
    packet_ae h G] with ω h₁ h₂ h₃ h₄ h₅
  simp only [h₁, h₂, h₃, h₄, h₅, Pi.smul_apply, smul_eq_mul]
  ring

theorem radius_eventually {X Y : Plane.Place} (hxy : X ≠ Y) :
    ∀ᶠ t in 𝓝[>] (0 : ℝ), legRadius X Y t = t/4 := by
  have hd := dist_pos.mpr hxy
  have ht : Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) := nhdsWithin_le_nhds
  filter_upwards [ht.eventually_lt_const (half_pos hd)] with t h
  exact min_eq_left (by linarith only [h])

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {R : WightmanFamily 2} (M : RealTime.Unit.Model μ R p)
    (hμ : IsSubsequentialScalingLimit ν p a (Probe.law μ p))
    {Δ : ℝ} (hs : IsScaleCovariant (Probe.law μ p) Δ)
    {m : Space (Probe.law μ p)} {X Y Z : Plane.Place}

theorem reflect_packet {F G : Ambient (Probe.law μ p)} (hf : Bounded F) :
    reflectLp hμ (axis 0) (packet (μ := Probe.law μ p) F G) =
      packet (μ := Probe.law μ p) (reflectLp hμ (axis 0) F) (reflectLp hμ (axis 0) G) :=
  (packet_pull ((mirror (axis 0)).preserving hμ) hf G).symm

theorem shift_packet {F G : Ambient (Probe.law μ p)} (hf : Bounded F) (v : Point 2) :
    shiftLp hμ v (packet (μ := Probe.law μ p) F G) =
      packet (μ := Probe.law μ p) (shiftLp hμ v F) (shiftLp hμ v G) :=
  (packet_pull (shift_preserving hμ v) hf G).symm

theorem pair_front (hm : Mode hs Δ m) (X Y : Plane.Place) {t : ℝ} (ht : 0 < t) :
    shiftLp hμ ((-t) • Diamond.time) (t^(2*Δ) • pairLeg hμ hs m X Y (t/4)) =
      packet (μ := Probe.law μ p) (front hμ hs Δ m X t) (front hμ hs Δ m Y t) := by
  have hb : Bounded (leg hμ hs Δ m X (t/4)) := insert_bounded hμ hs hm _ _
  have hc : Bounded (shiftLp hμ ((-t) • Diamond.time) (leg hμ hs Δ m X (t/4))) :=
    hb.pull (shift_preserving hμ _)
  rw [map_smul, pairLeg, shift_packet hμ hb, front, front, packet_smul hc,
    two_mul Δ, Real.rpow_add ht]

/-- The amplitudes have been inserted before the two bulk variables
are separated across the reflection plane. -/
def Reads (Δ : ℝ) (f : ℝ → GNS.space R) (F : ℝ → Ambient (Probe.law μ p)) : Prop :=
  ∀ᶠ t in 𝓝[>] (0 : ℝ), ∃ A ∈ localSpace (Probe.law μ p) (RealTime.below t),
    t^(2*Δ) • f t = realWave M hμ t A ∧ shiftLp hμ ((-t) • Diamond.time) A = F t

theorem single_reads (X : Plane.Place) (b : level hs (2*Δ)) :
    Reads M hμ Δ (singleWave M hμ hs X b) (front hμ hs (2*Δ) b.val X) := by
  filter_upwards [self_mem_nhdsWithin] with t (ht : 0 < t)
  refine ⟨t^(2*Δ) • leg hμ hs (2*Δ) b.val X (t/4),
    Submodule.smul_mem _ _ (leg_below hμ hs _ _ _ ht), ?_, ?_⟩
  · rw [map_smul]
    rfl
  · rw [map_smul]
    rfl

theorem double_reads (hm : Mode hs Δ m) (hxy : X ≠ Y) :
    Reads M hμ Δ (doubleWave M hμ hs m X Y)
      (fun t => packet (μ := Probe.law μ p) (front hμ hs Δ m X t) (front hμ hs Δ m Y t)) := by
  filter_upwards [self_mem_nhdsWithin, radius_eventually hxy] with t (ht : 0 < t) hr
  refine ⟨t^(2*Δ) • pairLeg hμ hs m X Y (t/4), Submodule.smul_mem _ _ ?_, ?_,
    pair_front hμ hs hm X Y ht⟩
  · exact packet_local (insert_bounded hμ hs hm _ _) (leg_below hμ hs _ _ _ ht)
      (leg_below hμ hs _ _ _ ht)
  · rw [doubleWave, hr, map_smul]

variable {f g : ℝ → GNS.space R} {F G : ℝ → Ambient (Probe.law μ p)}

theorem Reads.decays (hf : Reads M hμ Δ f F) (hg : Reads M hμ Δ g G)
    (h : Tendsto (fun t => ⟪F t, reflectLp hμ (axis 0) (G t)⟫_ℝ) (𝓝[>] (0 : ℝ)) (𝓝 0)) :
    Decays (fun t : ℝ => t^(2*Δ)) f g := by
  have hl := h.ofReal
  rw [Complex.ofReal_zero] at hl
  refine hl.congr' ?_
  filter_upwards [hf, hg] with t ht ht'
  obtain ⟨A, ha, hfa, he⟩ := ht
  obtain ⟨B, hb, hgb, he'⟩ := ht'
  rw [hfa, hgb, realWave_inner M hμ ha hb, he, he']

theorem Reads.bound (hf : Reads M hμ Δ f F) (hb : Uniform (Probe.law μ p) F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ t in 𝓝[>] (0 : ℝ), ‖t^(2*Δ) • f t‖ ≤ C := by
  obtain ⟨C, hc, h⟩ := hb
  refine ⟨C, hc, ?_⟩
  filter_upwards [hf, h] with t ht ht'
  obtain ⟨A, _, hfa, he⟩ := ht
  rw [hfa]
  refine (wave_norm_le M hμ t (complexVector A)).trans ?_
  rw [StripWindow.Interior.complex_norm, ← (shiftLp hμ ((-t) • Diamond.time)).norm_map A, he]
  have hn : ∀ᵐ ω ∂(Probe.law μ p).toMeasure, ‖F t ω‖ ≤ C := by
    simpa only [Real.norm_eq_abs] using ht'
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound hc hn

#check @packet_smul
#print axioms packet_smul
#check @radius_eventually
#print axioms radius_eventually
#check @reflect_packet
#print axioms reflect_packet
#check @shift_packet
#print axioms shift_packet
#check @pair_front
#print axioms pair_front
#check @Reads
#print axioms Reads
#check @single_reads
#print axioms single_reads
#check @double_reads
#print axioms double_reads
#check @Reads.decays
#print axioms Reads.decays
#check @Reads.bound
#print axioms Reads.bound

end StressTensor.IsingIII.EvenPair.Decay
end
