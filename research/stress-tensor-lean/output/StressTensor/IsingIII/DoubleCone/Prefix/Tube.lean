module

public import StressTensor.IsingIII.DoubleCone.Prefix.Basic
import OSReconstruction.SCV.IdentityTheorem
import Mathlib.Topology.Order.LeftRightNhds

/-! The fixed magnetic prefix retains a uniform gap. The remaining
positions have the tube growth required in the curved boundary comparison. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Prefix

open Filter Set QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTInfra.WickRotationReconstruction (wickRotate)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT UniqueCFT.GNS.Spectrum
open StressTensor.IsingIII.OPE.Buffered.Magnetic (Ordered vector)
open StressTensor.IsingIII.RealTime (Source)
open StressTensor.IsingIII.RealTime.Tube (PointC realPoint imagPart wickPoint)
open ComplexChart (wick)
open scoped InnerProductSpace Topology ContDiff

variable {l n k m : ℕ} {Y : Config 2 l} {X : Config 2 n} {z : ComplexConfig 2 n}
    {ν : CriticalState} {ζ : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {a : ℕ → ℝ} {p : NormalizationTest}
    {hσ : IsMagneticCFTLimit ν ζ μ R Δ} {ha : IsVanishingMesh a}

open StressTensor.IsingIII.RealTime.Kernel (ordered Fits delay)
open StressTensor.IsingIII.RealTime.Tube (closed region)
open Delay (forwardTube Margin TubeBound)
open QFTInfra.Foundation.Minkowski

private theorem opposite (hY : Ordered Y) (i : Fin l) :
    -wick (negative Y i) ∈ closed := by
  have h := RealTime.Tube.wickPoint_closed (a := -negative Y i)
    (show 0 ≤ -(negative Y i 0) from neg_nonneg.mpr (negative_lt hY i).le)
  rw [wickPoint_eq] at h
  have he : wick (-negative Y i) = -wick (negative Y i) := by
    funext j
    fin_cases j <;> simp [wick]
  rwa [he] at h

theorem attach_ordered (hY : Ordered Y) (hz : z ∈ forwardTube n) :
    attach Y z ∈ ordered (l+n) := by
  have hy : wick ∘ negative Y ∈ ordered l := by
    rw [← wickRotate_eq]
    exact RealTime.Kernel.wick_ordered _ (negative_strict hY)
  intro i hi
  refine adjacent (P := fun i j => attach Y z j - attach Y z i ∈ region) ?_ ?_ ?_
    i ⟨i.val+1,hi⟩ rfl
  · intro i j he
    have hj : i.val + 1 < l := he.symm ▸ j.isLt
    have h : (⟨i.val+1,hj⟩ : Fin l) = j := Fin.ext he
    simpa only [attach, Fin.append_left, h] using hy i hj
  · intro i j he
    have hj : i.val + 1 < n := he.symm ▸ j.isLt
    have h : (⟨i.val+1,hj⟩ : Fin n) = j := Fin.ext he
    simpa only [attach, Fin.append_right, h] using hz.1 i hj
  · intro i j _ _
    simp only [attach, Fin.append_left, Fin.append_right, Function.comp_apply, sub_eq_add_neg]
    exact RealTime.Tube.region_add (hz.2 j) (opposite hY i)

theorem attach_fits (hY : Ordered Y) {ε : ℝ} (hL : Fits (wick ∘ negative Y) ε)
    (hz : Margin z ε) : Fits (attach Y z) ε := by
  intro i hi
  refine adjacent (P := fun i j => attach Y z j - attach Y z i - delay (2*ε) ∈ closed)
    ?_ ?_ ?_ i ⟨i.val+1,hi⟩ rfl
  · intro i j he
    have hj : i.val + 1 < l := he.symm ▸ j.isLt
    have h : (⟨i.val+1,hj⟩ : Fin l) = j := Fin.ext he
    simpa only [attach, Fin.append_left, h] using hL i hj
  · intro i j he
    simp only [attach, Fin.append_right]
    exact hz.gap (Fin.lt_def.mpr (by omega))
  · intro i j _ _
    simp only [attach, Fin.append_left, Fin.append_right, Function.comp_apply]
    rw [sub_right_comm, sub_eq_add_neg _ (wick _)]
    exact RealTime.Tube.closed_add (hz.first j) (opposite hY i)

theorem attach_smooth (Y : Config 2 l) : ContDiff ℂ ∞ (attach (n := n) Y) := by
  apply contDiff_pi.mpr
  intro i
  induction i using Fin.addCases
  · simp only [attach, Fin.append_left]
    exact contDiff_const
  · simp only [attach, Fin.append_right]
    fun_prop

variable (D : Source hσ p ha) (M : RealTime.Unit.Model μ R p)
    (i j : Fin k → Fin 3) (e : Fin n ≃ Fin k ⊕ Fin m)

/-- Vacuum matrix element after adjoining an unsmeared magnetic bra. -/
def reading (Y : Config 2 l) (z : ComplexConfig 2 n) : ℂ :=
  RealTime.Kernel.mixed D M i j (extend l e) (attach Y z)

theorem reading_bound (hY : Ordered Y) : TubeBound (reading D M i j e Y) := by
  constructor
  · intro z hz
    have hmix := RealTime.Kernel.differentiable_mixed D M i j (extend l e)
    have hf := analyticAt_of_differentiableOn_product
      (RealTime.Kernel.ordered_open _) hmix (attach_ordered hY hz)
    exact (hf.contDiffAt (n := 1)).comp z (f := attach Y)
      ((attach_smooth Y).contDiffAt.of_le (by simp))
  · have hneg : wick ∘ negative Y ∈ ordered l := by
      rw [← wickRotate_eq]
      exact RealTime.Kernel.wick_ordered _ (negative_strict hY)
    have ht := RealTime.Kernel.room_small hneg
    obtain ⟨b,hb,hs⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp (mem_nhdsWithin_of_mem_nhds ht)
    refine ⟨min b 1, lt_min hb one_pos, (max D.cost (RealTime.Chain.magneticCost hσ p))^(l+n),
      3*(l+n), ?_⟩
    intro ε hε z hz
    have hfit := attach_fits hY (hs ⟨hε.1.le, hε.2.trans (min_le_left _ _)⟩).fits hz
    have he := RealTime.Kernel.mixed_bound D M i j (extend l e) hε.1
      (hε.2.trans (min_le_right _ _)) hfit
    rw [← div_eq_mul_inv, le_div_iff₀ (pow_pos hε.1 _), mul_comm] at he
    exact he

#check @attach_ordered
#print axioms attach_ordered
#check @attach_fits
#print axioms attach_fits
#check @attach_smooth
#print axioms attach_smooth
#check @reading_bound
#print axioms reading_bound

end StressTensor.IsingIII.DoubleCone.Prefix
end
