module

public import StressTensor.IsingIII.RadialSpin.Odd.Strain.Main
public import StressTensor.IsingIII.RadialSpin.Odd.Buffer.Main
import StressTensor.IsingIII.RadialSpin.Odd.Flow.Slope
import StressTensor.IsingIII.RadialSpin.Odd.Functional.Combination
import StressTensor.IsingIII.RadialSpin.Odd.Buffer.Bilinear
import StressTensor.IsingIII.RadialSpin.Odd.Buffer.Local
import Mathlib.Tactic.NormNum

/-! The dilation Ward charge acts as radial energy. The two readings
may be arbitrary square-integrable records on the two open sides
of the annulus. -/

@[expose] public section
namespace StressTensor.IsingIII.RadialSpin.Odd

open Filter UniqueCFT.Radial QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {η : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ}
    (h : IsMagneticCFTLimit ν z η R Δ) (p : NormalizationTest) (ha : IsVanishingMesh a)
    {W : Tensor →ₗ[ℝ] Space (Probe.law η p)}
    {ℓ : ℝ × ℝ} {C : ℝ} {T : StressInsertion} {χ : RealTest} {s : ℝ}
    {F G : Ambient (Probe.law η p)}

private theorem gap_radius : Real.exp (-Real.log 16) = 1/16 := by
  rw [Real.exp_neg, Real.exp_log (by norm_num), one_div]

/-- Both functionals read the same charge on finite magnetic products.
Locality in each variable extends the equality to the entire local spaces. -/
theorem dilation_slope
    (hW : Multiplet ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p) W)
    (hc : Joint.Coherent (data h p ha W)) (hT : IsStressEnergyTensor ν z η Δ ℓ T C)
    (hK : Joint.Represents (data h p ha W) T.kernel)
    (hχ : Cutoff χ) (hs : 0 < s) (hs' : s ≤ 1/1024)
    (hF : F ∈ localSpace (Probe.law η p) (inside (1/16)))
    (hG : G ∈ localSpace (Probe.law η p) (outside 1)) :
    dilation ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p)
      (entries W) s χ F G = slope (Probe.scale h p) (Real.log 16) F G := by
  have hμ := (Probe.full h p).isSubsequentialScalingLimit ha
  obtain ⟨_, _, hm, hb⟩ := magnet_facts h p ha
  have hJ : ∀ i j, Mode (Probe.scale h p) 3 (entries W i j) :=
    fun i j => hW.mode (Matrix.single i j 1)
  let B := dilationMap hμ (Probe.scale h p) hJ s hχ.compact -
    slopeMap (Probe.scale h p) (Real.log 16)
  have he (X Y : Ambient (Probe.law η p)) :
      B X Y = dilation hμ (Probe.scale h p) (entries W) s χ X Y -
        slope (Probe.scale h p) (Real.log 16) X Y := by
    simp only [B, sub_apply, dilationMap_apply, slopeMap_apply]
  have hrad : Continuous (radius : Point 2 → ℝ) := by unfold radius; fun_prop
  have hU : IsOpen (inside (1/16)) := isOpen_lt hrad continuous_const
  have hV : IsOpen (outside 1) := isOpen_lt continuous_const hrad
  rw [← sub_eq_zero, ← he]
  refine Density.of_bilinear hμ (Probe.conformal h p) hm hb hU hV B ?_ ?_ ?_ F hF G hG
  · intro Y hY X hX
    rw [he, dilation_cutoff_left hμ _ hJ hs hs' hχ hY X hX,
      slope_local_left _ _ _ _ (by rwa [gap_radius]), sub_zero]
  · intro X hX Y hY
    rw [he, dilation_cutoff_right hμ _ hJ hs hs' hχ hX Y hY,
      slope_local_right _ _ _ _ hY, sub_zero]
  intro m z' hz ho
  filter_upwards [eventually_flowGroup hV hz ho] with t ht
  intro n y hy hi
  filter_upwards [eventually_flowGroup hU hy hi] with r hr
  rw [he, dilation_charge h p ha hW hc hK hχ hr ht hs hs',
    flow_slope h p ha hc hT hK hχ hr ht, sub_self]

/-- An inner insertion of any radial energy pairs with every outer
record by multiplication by that energy. -/
theorem dilation_mode
    (hW : Multiplet ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p) W)
    (hc : Joint.Coherent (data h p ha W)) (hT : IsStressEnergyTensor ν z η Δ ℓ T C)
    (hK : Joint.Represents (data h p ha W) T.kernel)
    (hχ : Cutoff χ) (hs : 0 < s) (hs' : s ≤ 1/1024)
    {d : ℝ} {x : Space (Probe.law η p)} (hx : Mode (Probe.scale h p) d x)
    (hG : G ∈ localSpace (Probe.law η p) (outside 1)) :
    dilation ((Probe.full h p).isSubsequentialScalingLimit ha) (Probe.scale h p)
      (entries W) s χ (insertAt ((Probe.full h p).isSubsequentialScalingLimit ha)
        (Probe.scale h p) d x 0 s) G = d * ⟪x.val, G⟫ := by
  have hμ := (Probe.full h p).isSubsequentialScalingLimit ha
  have hb : s ≤ 1/16 := hs'.trans (by norm_num)
  have hF := insert_inside hμ (Probe.scale h p) d x 0 hs
  rw [insideAt_zero] at hF
  rw [dilation_slope h p ha hW hc hT hK hχ hs hs' (Shear.inside_mono hb hF) hG,
    insertAt, place_apply, shiftLp_zero]
  exact slope_mode_pair hμ (Probe.conformal h p) (Real.log_pos (by norm_num : (1:ℝ) < 16))
    hs (by rwa [gap_radius]) hx hG

end StressTensor.IsingIII.RadialSpin.Odd
