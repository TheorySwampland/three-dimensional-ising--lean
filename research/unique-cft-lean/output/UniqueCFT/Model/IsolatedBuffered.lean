module

public import UniqueCFT.Model.IsolatedRate
public import UniqueCFT.Lattice.Isolated.Conditional
public import UniqueCFT.Entropy.Isolated.Buffered
public import UniqueCFT.Entropy.Isolated.LatticeScale

/-!
# The marked-cap estimate on the physical record net

Both lattice windows use the same boundary line. The fixed collars in
the separated comparison are independent of the sampling mesh. The
lower logarithmic envelope is taken along the original sequence.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Planar Entropy.Isolated Geometry.Pulse
open Coupling (globalGerm)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory Filter Set Real
open scoped ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {α : ℝ} {μ : FieldLaw}
    {t : ℕ → ℝ} {y x C R : ℝ}

/-- A far exterior cutoff is the only large-volume input in this step. -/
theorem BalancedTangent.buffered_of_tail (h : BalancedTangent ν p α t μ y x)
    (D : Records μ) (hc : Isolated.StripConstant ν C)
    (ht : ∀ B : Set ℂ, IsOpen B → Bornology.IsBounded B →
      Isolated.SmallTail ν (fun n => exp (t n)) B)
    (hf : contactEnvelope ν t (log R) ≠ ⊤) :
    Buffered (vacuum globalGerm μ.toMeasure) D.net R (radiusFee ν t C R) := by
  intro L m d e X Y A B₁ B hL hm hd he hr hsq hX hY hA han h₁ hn hB hb
    hxy hy₁ h₁b hx h₀ hi hu hp
  have hx₀ := hx.trans ((slice_subset hd).trans (Pulse.shallow_inside hm hr))
  have hy := hb.subset (subset_closure.trans (hy₁.trans (subset_closure.trans h₁b)))
  have hx' := hy.subset (subset_closure.trans hxy)
  have hN : Tendsto (fun n => exp (t n)) atTop atTop := tendsto_exp_atTop.comp h.late
  apply le_of_forall_lt_imp_le_of_dense
  intro z hz
  apply hc.rate h.late hL he hr hf
  have ha : ∀ᶠ n in atTop, exp (-t n) = (exp (t n))⁻¹ := Eventually.of_forall fun n => exp_neg _
  filter_upwards [Isolated.transfer_of_tail D h.field hN ha hX hx' hY hy
    (open_capWindow _ _) (window_cap R L).bounded hA han h₁ hn hB hb hxy hy₁ h₁b
    hx₀ h₀ hi (ht B hB hb) hz] with n hn
  exact hn.trans_le (eraseCost_magnify_bound (planeStripEntropy ν) (Isolated.stripRate_bdd ν)
    (exp_pos _) hL hm hd he hr hsq ⟨hX.measurableSet,hx'⟩ ⟨hB.measurableSet,hb⟩
    (subset_closure.trans hx) hu (subset_closure.trans (hx₀.trans hi)) hp)

end UniqueCFT
end
