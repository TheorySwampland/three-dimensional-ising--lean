module

public import StressTensor.Lower.Radial.Local
public import StressTensor.Lower.Radial.Separated
public import StressTensor.Bump.Exchange

/-! A local finite-order estimate suffices on a compact neighborhood of
the strain support, a positive distance from either magnetic probe.
The affine reading is never evaluated on an overlapping configuration. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower.Radial

open MeasureTheory Filter QFTInfra.Foundation Metric
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology Pointwise

variable {η : FieldLaw} {R δ : ℝ} {f g : RealTest} {v : Fin 3 → RealTest}
    {L : (Point 2 → Tensor) → ℝ} {K : Set (Point 2)} {N : ℕ}
    {H : Point 2 → Tensor} {S : Ward.Reading}

theorem Local.tendsto (h : Local L K N) (hK : IsCompact K) (hH : IsTensorTest H)
    (ht : ∀ x, (H x).trace = 0) (hδ : 0 < δ) (hs : tsupport H + closedBall 0 δ ⊆ K) :
    Tendsto (fun r => ∫ x, L (Bump.tensor r x (H x))) (𝓝[>] 0) (𝓝 (L H)) := by
  obtain ⟨L',hl,ho,he⟩ := h.extend hK
  rw [← he H ⟨hH, Mollifier.common_support hδ hs, ht⟩]
  refine (Bump.tendsto_exchange ho hl hK hH hδ hs).congr' ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)]
    with r hr hr'
  refine integral_congr_ae (Eventually.of_forall fun x => he _ ?_)
  refine ⟨Bump.tensor_test hr x (hH.2.1 x),?_,fun y => ?_⟩
  · exact (Bump.window_support hr hH.1 x).trans ((Set.add_subset_add Set.Subset.rfl
      (closedBall_subset_closedBall ((half_le_self (le_of_lt hr)).trans (le_of_lt hr')))).trans hs)
  rw [Bump.tensor_apply,Matrix.trace_smul,ht,smul_zero]

def region (R : ℝ) (v : Fin 3 → RealTest) : Set (Point 2) :=
  tsupport (strain v) + closedBall 0 R

theorem compact_region (R : ℝ) (hv : Velocity R v) : IsCompact (region R v) :=
  (Ward.strain_test hv.compact).1.isCompact.add (isCompact_closedBall _ _)

theorem clear_region (hp : Pair R f g) (hv : Velocity R v) :
    ∀ t ∈ region R v, ∀ i, ∀ y ∈ tsupport ⇑(![f,g] i), R < ‖y - t‖ := by
  intro t ht i y hy
  obtain ⟨x,hx,z,hz,rfl⟩ := Set.mem_add.mp ht
  have hd := hp.separated hv hx i y hy
  rw [mem_closedBall,dist_zero_right] at hz
  have h' := norm_add_le (y-(x+z)) z
  rw [show y - (x+z) + z = y-x by abel] at h'
  exact lt_of_not_ge fun hb => hd.not_ge (h'.trans (by linarith only [hb,hz]))

/-- Local test bounds for the one separated double-probe experiment.
The order can depend on the tests, the scale and the compact support. -/
def Regular (S : Ward.Reading) : Prop :=
  ∀ {R : ℝ} {f g : RealTest} {v : Fin 3 → RealTest},
    Pair R f g → Velocity R v →
      ∃ N, Local (fun H => S 2 H ![f,g]) (region R v) N

/-- This form is also obtainable directly from a coarse affine experiment
with no distributional order estimate. -/
def Integrated (η : FieldLaw) (S : Ward.Reading) : Prop :=
  ∀ {R : ℝ} {f g : RealTest} {v : Fin 3 → RealTest},
    Pair R f g → Velocity R v → S 2 0 ![f,g] = 0 ∧
      Tendsto (fun r => ∫ x, S 2 (Bump.tensor r x (strain v x)) ![f,g])
        (𝓝[>] 0) (𝓝 (Ward.response η 0 v ![f,g]))

theorem Regular.integrated (h : Regular S) (hw : SeparatedWard η S) : Integrated η S := by
  intro R f g v hp hv
  obtain ⟨N,hn⟩ := h hp hv
  refine ⟨hn.zero,?_⟩
  rw [← hw hp hv]
  exact hn.tendsto (compact_region R hv) (Ward.strain_test hv.compact)
    hv.traceless hp.positive Set.Subset.rfl

theorem regular_of_order (hlin : Ward.IsLinearReading S)
    (ho : ∀ {R : ℝ} {f g : RealTest} {v : Fin 3 → RealTest},
      Pair R f g → Velocity R v → ∃ N, Mollifier.Order (fun H => S 2 H ![f,g]) (region R v) N) :
    Regular S := by
  intro R f g v hp hv
  obtain ⟨N,hN⟩ := ho hp hv
  exact ⟨N,Local.of_order hN (hlin _ _ hp.compact)⟩

end StressTensor.Lower.Radial
end
