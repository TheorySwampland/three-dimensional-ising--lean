module

public import StressTensor.IsingIII.RadialSpin.Odd.Field
public import StressTensor.IsingIII.RadialSpin.Odd.Bind.Continuity
public import StressTensor.IsingIII.RadialSpin.Odd.Flux.Basic
import StressTensor.Shear.Matrix.Cluster
import Mathlib.Tactic.Linarith

/-! Place one current and one stress insertion inside the same sphere.
Translation invariance of the outer primary exchanges the two insertions
after reversing their displacement. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.RadialSpin.Odd.Collision

open MeasureTheory UniqueCFT.Radial UniqueCFT.Coupling QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped RealInnerProductSpace
open Joint.Probe (packet packet_local)

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {Δ s : ℝ} (hμ : IsSubsequentialScalingLimit ν p a μ) (hcf : IsConformalField μ Δ)
    {J T : Field μ} {Y : Space μ}

/-- Keep the two radial degrees independent so that reversing the displacement
can exchange the roles of the two fields. -/
def kernelDegree (hs : IsScaleCovariant μ Δ) (d e : ℝ) (J T : Field μ) (s : ℝ)
    (Y : Space μ) : Flux.Kernel :=
  fun a b i j x => bind (insertAt hμ hs d (J a b) x s) (insertAt hμ hs e (T i j) 0 s) Y.val

variable {d e : ℝ}

theorem continuous_kernel_degree (hJ : Conserved hμ hcf.1 d J) (T : Field μ) (s : ℝ)
    (Y : Space μ) (a b i j : Fin 3) :
    Continuous (kernelDegree hμ hcf.1 d e J T s Y a b i j) :=
  bind_insert_continuous hμ hcf.1 (hJ.mode a b) s _ _

theorem kernel_trace_degree (hJ : Conserved hμ hcf.1 d J) (ht : ∑ i, T i i = 0)
    (s : ℝ) (Y : Space μ) (x : Point 2) (a b : Fin 3) :
    ∑ j, kernelDegree hμ hcf.1 d e J T s Y a b j j x = 0 := by
  have hz : (∑ j, insertAt hμ hcf.1 e (T j j) 0 s) = 0 := by
    simp only [insertAt, ← Finset.smul_sum, ← map_sum, ← Submodule.coe_sum, ht,
      Submodule.coe_zero, map_zero, smul_zero]
  have hb := insert_bounded hμ hcf.1 (hJ.mode a b) x s
  simp only [kernelDegree, ← bindMap_apply hb, ← sum_apply, ← map_sum, hz, map_zero, zero_apply]

private theorem small (u : Space μ) (hs : 0 < s) (hs' : s ≤ 1/1024)
    {x : Point 2} (hx : radius x < 1/4) :
    insertAt hμ hcf.1 d u x s ∈ localSpace μ (inside (1/2)) := by
  rw [← insideAt_zero]
  exact localSpace_mono μ (insideAt_subset (by rw [sub_zero]; linarith only [hs', hx]))
    (insert_inside hμ hcf.1 d u x hs)

private theorem shift_insert (u : Space μ) (x y : Point 2) (s : ℝ) :
    shiftLp hμ y (insertAt hμ hcf.1 d u x s) = insertAt hμ hcf.1 d u (y+x) s := by
  rw [insertAt, insertAt, place_apply, place_apply, map_smul, shiftLp_add]

private theorem outer_shift {P : Ambient μ} (hP : P ∈ localSpace μ (inside (1/2)))
    (hY : UniqueCFT.Radial.Primary hμ hcf.1 d Y) {x : Point 2} (hx : radius x < 1/4) :
    ⟪P, Y.val⟫ = ⟪shiftLp hμ (-x) P, Y.val⟫ := by
  have hbound : 1/2 + radius (-x) ≤ 1 := by
    rw [show radius (-x) = radius x by simp [radius]]
    linarith only [hx]
  have he := hY.outer_shift hμ hcf (by norm_num : (0 : ℝ) < 1/2) hbound hP
  simp only [outerPair_apply, Real.one_rpow, one_mul, place_apply, shiftLp_zero,
    Real.log_one, neg_zero, move_zero] at he
  exact (real_inner_comm Y.val P).trans (he.symm.trans (real_inner_comm _ _))

/-- The exchange is valid on the whole cutoff annulus. No translation
law for the value of the outer representative is required. -/
theorem kernel_swap_degree (hJ : Conserved hμ hcf.1 d J) (hT : Conserved hμ hcf.1 e T)
    (hs : 0 < s) (hs' : s ≤ 1/1024) (hY : UniqueCFT.Radial.Primary hμ hcf.1 d Y)
    {x : Point 2} (hx : radius x < 1/4) (a b i j : Fin 3) :
    kernelDegree hμ hcf.1 d e J T s Y a b i j x =
      kernelDegree hμ hcf.1 e d T J s Y i j a b (-x) := by
  let U := insertAt hμ hcf.1 d (J a b) x s
  let V := insertAt hμ hcf.1 e (T i j) 0 s
  have hu : Bounded U := insert_bounded hμ hcf.1 (hJ.mode a b) x s
  have hp : packet (μ := μ) U V ∈ localSpace μ (inside (1/2)) :=
    packet_local hu (small hμ hcf _ hs hs' hx) (small hμ hcf _ hs hs' (by norm_num [radius]))
  have he : shiftLp hμ (-x) (packet (μ := μ) U V) =
      packet (μ := μ) (shiftLp hμ (-x) U) (shiftLp hμ (-x) V) :=
    (packet_pull (shift_preserving hμ (-x)) hu V).symm
  unfold U V at he
  rw [shift_insert hμ hcf, shift_insert hμ hcf, neg_add_cancel, add_zero, Shear.Element.packet_swap
    (insert_bounded hμ hcf.1 (hJ.mode a b) 0 s) (insert_bounded hμ hcf.1 (hT.mode i j) (-x) s)] at he
  exact (outer_shift hμ hcf hp hY hx).trans (congrArg (fun F => ⟪F, Y.val⟫) he)

/-! Degree-three specializations. -/

def kernel (hs : IsScaleCovariant μ Δ) (J T : Field μ) (s : ℝ) (Y : Space μ) : Flux.Kernel :=
  fun a b i j x => bind (insertAt hμ hs 3 (J a b) x s) (insertAt hμ hs 3 (T i j) 0 s) Y.val

theorem continuous_kernel (hJ : Conserved hμ hcf.1 3 J) (T : Field μ) (s : ℝ)
    (Y : Space μ) (a b i j : Fin 3) :
    Continuous (kernel hμ hcf.1 J T s Y a b i j) :=
  continuous_kernel_degree hμ hcf (e := 3) hJ T s Y a b i j

theorem kernel_trace (hJ : Conserved hμ hcf.1 3 J) (ht : ∑ i, T i i = 0)
    (s : ℝ) (Y : Space μ) (x : Point 2) (a b : Fin 3) :
    ∑ j, kernel hμ hcf.1 J T s Y a b j j x = 0 :=
  kernel_trace_degree hμ hcf (e := 3) hJ ht s Y x a b

theorem kernel_swap (hJ : Conserved hμ hcf.1 3 J) (hT : Conserved hμ hcf.1 3 T)
    (hs : 0 < s) (hs' : s ≤ 1/1024) (hY : UniqueCFT.Radial.Primary hμ hcf.1 3 Y)
    {x : Point 2} (hx : radius x < 1/4) (a b i j : Fin 3) :
    kernel hμ hcf.1 J T s Y a b i j x = kernel hμ hcf.1 T J s Y i j a b (-x) :=
  kernel_swap_degree hμ hcf hJ hT hs hs' hY hx a b i j

end StressTensor.IsingIII.RadialSpin.Odd.Collision
end
