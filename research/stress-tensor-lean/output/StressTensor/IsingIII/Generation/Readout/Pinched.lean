module

public import StressTensor.IsingIII.RealTime.Source
public import StressTensor.Joint.Probe.Exchange
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Two independent positive bumps in a fixed stress background. The
bumps need not be time ordered. Each one is first replaced by its own
exterior prediction, keeping the original magnetic normalization. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Generation.Readout

open Filter MeasureTheory QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology InnerProductSpace
open UniqueCFT.Radial (Ambient localSpace localSpace_mono)
open Joint.Probe (packet packet_ae)

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ C : ℝ} {a : ℕ → ℝ} {p : NormalizationTest}
    {ℓ : ℝ × ℝ} {T : StressInsertion}
    {h : IsMagneticCFTLimit ν z μ R Δ} {ha : IsVanishingMesh a}
    {q x y : Point 2} {ρ : ℝ}

theorem far (hd : 2 * (2 * ρ) < dist x y) (hρ : 0 < ρ) :
    Metric.ball x (2 * ρ) ⊆ Joint.exterior y ρ := by
  intro w hw
  change ρ < dist w y
  have ht := dist_triangle x w y
  rw [dist_comm x w] at ht
  linarith only [hd, hρ, Metric.mem_ball.mp hw, ht]

theorem packet_value (D : RealTime.Source h p ha) (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (A : Tensor)
    (hρ : 0 < ρ) (hd : Joint.Apart (Sum.elim ![q] ![x,y]) (2 * ρ)) :
    T.kernel 1 2 ![q] ![x,y] ![A] =
      ⟪D.data.stress q ρ A, packet (μ := Probe.law μ p)
        (Probe.representative h p x ρ) (Probe.representative h p y ρ)⟫_ℝ := by
  have hr : Joint.DisjointRadii (Sum.elim ![q] ![x,y]) (fun _ => ρ) :=
    ⟨fun _ => hρ, fun i j hij =>
      (show ρ + ρ < 2 * (2 * ρ) by linarith only [hρ]).trans (hd i j hij)⟩
  rw [D.separated hℓ hT _ _ _ _ hr, L2.inner_def]
  refine integral_congr_ae ?_
  have hb := (Probe.representative_shell h p x).bound _ hρ
  filter_upwards [packet_ae hb (Probe.representative h p y ρ)] with ω hω
  rw [Real.inner_apply, hω]
  simp only [Fintype.prod_sum_type, Joint.ShellData.slot, Sum.elim_inl, Sum.elim_inr,
    Fin.prod_univ_one, Fin.prod_univ_two]
  rfl

/-- A shell outside the two independent narrowing tests sees the
separated three-point kernel in the common lattice units. -/
theorem pinched (D : RealTime.Source h p ha) (hℓ : 0 < ℓ.1 ∧ 0 < ℓ.2)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (A : Tensor)
    (hρ : 0 < ρ) (hd : Joint.Apart (Sum.elim ![q] ![x,y]) (2 * ρ))
    {f g : ℕ → RealTest} (hf : Joint.Pinches x f) (hg : Joint.Pinches y g) :
    Tendsto (fun n => Joint.probeScale μ p ^ 2 *
      ∫ ω, D.data.stress q ρ A ω * ω (f n) * ω (g n) ∂(Probe.law μ p).toMeasure)
      atTop (𝓝 (T.kernel 1 2 ![q] ![x,y] ![A])) := by
  let η := Probe.law μ p
  let S := D.data.stress q ρ A
  have hv := Probe.representative_family h p
  have hl := Probe.full h p
  have hs := Probe.scale h p
  obtain ⟨X,B,hX,hx⟩ := hf.capped h hl hs hv hρ
  obtain ⟨Y,hY,hy⟩ := hg.forecast h hl hs hv hρ
  have hb (w : Point 2) := (Probe.representative_shell h p w).bound _ hρ
  have ht := Joint.Probe.packet_tendsto hX hY (B := B) (hx.mono fun _ hn => hn.1) (hb x) (hb y)
  have hU : Metric.ball q ρ ⊆ Joint.exterior x ρ :=
    (Metric.ball_subset_ball (by linarith only [hρ] : ρ ≤ 2 * ρ)).trans
      (far (hd (.inl 0) (.inr 0) (by decide)) hρ)
  have hV : Metric.ball q ρ ⊆ Joint.exterior y ρ :=
    (Metric.ball_subset_ball (by linarith only [hρ] : ρ ≤ 2 * ρ)).trans
      (far (hd (.inl 0) (.inr 1) (by decide)) hρ)
  rw [packet_value D hℓ hT A hρ hd]
  refine ((tendsto_const_nhds (x := S)).inner (𝕜 := ℝ) ht).congr' ?_
  filter_upwards [hx,hy,hg _ hρ] with n hn hn' hgn
  obtain ⟨hc,hX',F,hF,hfx⟩ := hn
  obtain ⟨_,H,hH,hgy⟩ := hn'
  have hlx : X n ∈ localSpace η (Joint.exterior y ρ) :=
    localSpace_mono η (far (hd (.inr 0) (.inr 1) (by decide)) hρ) hX'
  have hsupport : tsupport (g n : Point 2 → ℝ) ⊆ Joint.exterior x ρ :=
    (closure_minimal hgn.support Metric.isClosed_closedBall).trans
      ((Metric.closedBall_subset_ball (by linarith only [hρ] : ρ < 2 * ρ)).trans
        (far (hd (.inr 1) (.inr 0) (by decide)) hρ))
  have hlh := Joint.Probe.local_evaluation hgn.hasCompactSupport hsupport hH
  have hZ := Joint.Probe.product_ae (Probe.magnetic h p) hF hH
  rw [← Joint.Probe.exchange hU hV hfx hgy hlh hlx ⟨B,hc⟩ hZ (D.localized q A hρ),
    L2.inner_def, ← integral_const_mul]
  refine integral_congr_ae ?_
  filter_upwards [hZ,hF,hH] with ω hω hu hv'
  rw [Real.inner_apply, hω, hu, hv']
  ring

end StressTensor.IsingIII.Generation.Readout
end
