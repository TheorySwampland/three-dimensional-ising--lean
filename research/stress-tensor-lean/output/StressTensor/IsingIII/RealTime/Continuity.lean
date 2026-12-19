module

public import StressTensor.IsingIII.RealTime.Block
import StressTensor.KernelScale.Normalized

/-! Strong continuity in the spatial center. Truncating a fixed L²
argument gives a uniform approximation over all centers because the
pointwise bound on the other factor is uniform in the center. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RealTime

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open UniqueCFT.Diamond.Domain.Magnetic.Plane (Place join join_zero join_succ foot foot_join join_foot join_shift)
open scoped InnerProductSpace ComplexConjugate

attribute [local instance] Wick.plane_le
open UniqueCFT.Entropy.Kosaki UniqueCFT.Radial
open scoped Topology

variable {X : Type*} [TopologicalSpace X] {η : FieldLaw}
    {f : X → Ambient η} {B : ℝ}

theorem packet_continuous (hf : Continuous f)
    (hb : ∀ x, ∀ᵐ ω ∂η.toMeasure, |f x ω| ≤ B) (g : Ambient η) :
    Continuous fun x => Joint.Probe.packet (μ := η) (f x) g := by
  obtain ⟨u, hu, ht⟩ := mem_closure_iff_seq_limit.mp (KernelScale.dense_bounded η g)
  let F (n : ℕ) (x : X) := Joint.Probe.packet (μ := η) (f x) (u n)
  have hc (n : ℕ) : Continuous (F n) := by
    obtain ⟨C, _, hC⟩ := hu n
    refine continuous_iff_continuousAt.mpr fun x => ?_
    refine tendsto_iff_norm_sub_tendsto_zero.mpr ?_
    have h := ((hf.tendsto x).sub_const (f x)).norm.const_mul C
    rw [sub_self, norm_zero, mul_zero] at h
    refine squeeze_zero (fun _ => norm_nonneg _) (fun y => ?_) h
    simpa only [sub_self, norm_zero, mul_zero, zero_add] using
      (Joint.Probe.packet_dist (μ := η) (G := u n) (hb y) ⟨_, hb x⟩ hC)
  have hl : TendstoUniformly F (fun x => Joint.Probe.packet (μ := η) (f x) g) atTop := by
    refine Metric.tendstoUniformly_iff.mpr fun ε hε => ?_
    have he := ((tendsto_const_nhds (x := g)).sub ht).norm.const_mul B
    rw [sub_self, norm_zero, mul_zero] at he
    filter_upwards [he.eventually_lt_const hε] with n hn
    intro x
    obtain ⟨C, _, hC⟩ := hu n
    rw [dist_eq_norm]
    refine lt_of_le_of_lt ?_ hn
    simpa only [sub_self, norm_zero, mul_zero, add_zero] using
      (Joint.Probe.packet_dist (μ := η) (G := g) (hb x) ⟨_, hb x⟩ hC)
  exact hl.continuous (Eventually.of_forall hc).frequently

theorem multiplier_continuous (hf : Continuous f)
    (hb : ∀ x, ∀ᵐ ω ∂η.toMeasure, |f x ω| ≤ B)
    (hc : ∀ x, Joint.Capped (μ := η) (f x)) (u : Bulk η) :
    Continuous fun x => multiplier (hc x) u := by
  have hr (g : Ambient η) : Continuous fun x => multiplier (hc x) (complexVector g) := by
    simp_rw [multiplier_real]
    exact (Complex.ofRealCLM.compLpL 2 η.toMeasure).continuous.comp
      (packet_continuous hf hb g)
  rw [← complexVector_parts u]
  simp only [map_add, map_smul]
  exact (hr (Entropy.Kosaki.realPart u)).add ((hr (imagPart u)).const_smul Complex.I)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    {h : IsMagneticCFTLimit ν z μ R Δ} {p : NormalizationTest} {ha : IsVanishingMesh a}
namespace Source

variable (D : Source h p ha) (M : Unit.Model μ R p)
    (i j : Fin 3) {s t : ℝ}

theorem bare_continuous (A : Tensor) (hs : 0 < s) (ht : 0 < t) (ξ : GNS.space R) :
    Continuous fun y => D.bare M y A hs ht ξ := by
  let hμ := tangent h p ha
  let L := (M.receiveIso hμ (-s)).toContinuousLinearMap.adjoint
  have hq : Continuous (join 0) :=
    Diamond.Domain.Magnetic.Plane.continuous_join.comp (continuous_const.prodMk continuous_id)
  obtain ⟨_, _, hb⟩ := D.shell_bound
  have hp := lt_min hs ht
  exact L.continuous.comp (multiplier_continuous ((D.continuous _ A).comp hq)
    (fun y => hb A (join 0 y) _ hp) (fun y => D.capped _ _ hp) (M.receiveIso hμ t ξ))

theorem gap_continuous (hs : 0 < s) (ht : 0 < t) (ξ : GNS.space R) :
    Continuous fun y => D.gap M y i j hs ht ξ :=
  (D.bare_continuous M (component i j) hs ht ξ).const_smul (phase i j)

theorem block_continuous (m n : ℕ) (ξ : GNS.space R) :
    Continuous fun y => D.block M y i j m n ξ :=
  (undo R m (width m n)).adjoint.continuous.comp
    (D.gap_continuous M i j (width_pos m n) (width_pos m n) (undo R n (width m n) ξ))

end Source
end StressTensor.IsingIII.RealTime
end
