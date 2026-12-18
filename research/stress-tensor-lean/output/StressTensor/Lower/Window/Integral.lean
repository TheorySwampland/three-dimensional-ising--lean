module

public import StressTensor.Lower.Window.Grid
public import StressTensor.Lower.Window.Point
public import StressTensor.Lower.Probe
public import StressTensor.Lower.Clear

/-! Integrating the actual exterior readings over a stress window.
The two magnetic supports need not be disjoint from one another.
The shell limit suffices without a separately assumed smeared limit. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower.Window

open MeasureTheory Filter QFTInfra.Foundation StressTensor.Joint
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Transfer
open scoped Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ}
    {μ η : FieldLaw} {z : ℝ → NormalizationFactor} {Δ ρ : ℝ} {f : Fin 2 → RealTest}
    {L : ℝ → ℝ × ℝ} {B : Insertion μ} {H : Point 2 → Tensor}

def table (ν : CriticalState) (z : ℝ → NormalizationFactor) (L : ℝ → ℝ × ℝ)
    (H : Point 2 → Tensor) (f : Fin 2 → RealTest) (b : ℝ) (o : Site) : ℝ :=
  reading ν z L b o (H (latticePoint b o)) (f 0) (f 1)

def response (B : Insertion μ) (H : Point 2 → Tensor) (f : Fin 2 → RealTest)
    (ρ : ℝ) (x : Point 2) : ℝ :=
  pairing (B x ρ (H x)) (f 0) (f 1)

theorem table_zero {b : ℝ} {o : Site} (hh : H (latticePoint b o) = 0) :
    table ν z L H f b o = 0 := by
  simp [table,reading,stress,hh,contract]

theorem integral_eq (ν : CriticalState) (z : ℝ → NormalizationFactor)
    (L : ℝ → ℝ × ℝ) (H : Point 2 → Tensor) (f : Fin 2 → RealTest)
    {b : ℝ} (hb : 0 < b) :
    (∑' o, b^3 * table ν z L H f b o) = smearedMoment ν z (L b⁻¹) b H f := by
  apply tsum_congr
  intro o
  rw [table,reading,← integral_const_mul]
  refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
  dsimp only
  rw [stress,contract_comm, ← mul_assoc,mul_div_cancel₀ _ (pow_ne_zero 3 hb.ne'),
    Fin.prod_univ_two]
  rfl

theorem table_limit (w : Realization ν p a μ) (h : StressAt ν p μ L B) (hm : Magnetic μ Δ)
    (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z η) (hn : IsNonzeroLaw η)
    (hf : IsCompactFamily f) (hH : IsTensorTest H) (hρ : 0 < ρ) (hc : Clear H f ρ) :
    Along a (fun j => table ν z L H f (a j))
      (fun x => (probeScale η p)^2 * response B H f ρ x) := by
  intro s hs x o ho
  by_cases hx : x ∈ tsupport H
  · exact moving_reading (w.comp hs) h hm hl hn ho hρ
      (fun i k => ((hH.2.2 i k).continuous.tendsto _).comp ho)
      (hf 0) (hf 1) (hc x hx 0) (hc x hx 1)
  obtain ⟨T,hT⟩ := linear_of_stress w h x ρ hρ
  have hz : response B H f ρ x = 0 := by
    unfold response pairing
    rw [← hm.vector_pair,image_eq_zero_of_notMem_tsupport hx,hT,map_zero,inner_zero_left]
  simp only [hz,mul_zero]
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [ho.eventually ((isClosed_tsupport H).isOpen_compl.mem_nhds hx)] with j hj
  exact (table_zero (image_eq_zero_of_notMem_tsupport hj)).symm

theorem realized_limit (w : Realization ν p a μ) (h : StressAt ν p μ L B) (hm : Magnetic μ Δ)
    (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z η) (hn : IsNonzeroLaw η)
    (hf : IsCompactFamily f) (hH : IsTensorTest H) (hρ : 0 < ρ) (hc : Clear H f ρ) :
    Tendsto (fun j => smearedMoment ν z (L (a j)⁻¹) (a j) H f) atTop
      (𝓝 ((probeScale η p)^2 * ∫ x, response B H f ρ x)) := by
  rw [← integral_const_mul]
  refine ((table_limit w h hm hl hn hf hH hρ hc).integral w.limit.1 hH.1.isCompact
    (fun _ _ hy => table_zero (image_eq_zero_of_notMem_tsupport hy)) ?_).congr
    (fun j => integral_eq ν z L H f (w.limit.1.1 j))
  intro j
  obtain ⟨S,hS⟩ := Agreement.finite_tensor (w.limit.1.1 j) hH
  exact ⟨S, fun y hy => table_zero (hS y hy)⟩

/-- Full positive-real mesh convergence for this exterior configuration.
This result does not assume a joint limit or a formula for three points. -/
theorem exterior_limit (hμ : IsSubsequentialScalingLimit ν p a μ) (h : StressAt ν p μ L B)
    (hm : Magnetic μ Δ) (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z η) (hn : IsNonzeroLaw η)
    (hf : IsCompactFamily f) (hH : IsTensorTest H) (hρ : 0 < ρ) (hc : Clear H f ρ) :
    Tendsto (fun b => smearedMoment ν z (L b⁻¹) b H f) (𝓝[>] 0)
      (𝓝 ((probeScale η p)^2 * ∫ x, response B H f ρ x)) := by
  apply UniqueCFT.tendsto_of_vanishing_mesh
  intro b hb
  apply tendsto_of_subseq_tendsto
  intro s hs
  have he : IsVanishingMesh (b ∘ s) := ⟨fun _ => hb.1 _,hb.2.comp hs⟩
  obtain ⟨t,_,⟨w⟩⟩ := exists_realization (ν := ν)
    ((full_in_probe hμ hl hn).1.isSubsequentialScalingLimit he)
  exact ⟨t,realized_limit w h hm hl hn hf hH hρ hc⟩

end StressTensor.Lower.Window
end
