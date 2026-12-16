module

public import UniqueCFT.Model.Isolated
public import UniqueCFT.Lattice.FiniteArm.Diagonal
public import UniqueCFT.Entropy.Isolated.LatticeFinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-!
# Deletion at each fixed positive length

The lattice comparison ends with the finite excess of the marked
cap. Only after transferring its two information readings do we take
the lower envelope. The mark and the physical length stay fixed.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT

open Entropy Entropy.Sweep Entropy.Planar Entropy.Isolated Geometry.Pulse
open Selection Selection.FiniteArm Filter Set Real MeasureTheory
open Coupling (globalGerm)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ENNReal

variable {ν : CriticalState} {p : NormalizationTest} {μ : FieldLaw}
    {t : ℕ → ℝ} {C R b z e L : ℝ} {g : ℝ → ℝ}

theorem Isolated.StripConstant.secant (hc : Isolated.StripConstant ν C)
    (ht : Tendsto t atTop atTop) (hL : 0 < L) (he : 0 < e) (hr : e < R)
    (hf : SecantBound ν t (log R) b)
    (hz : ∀ᶠ n in atTop, z < excess (planeEntropy ν) (exp (t n)*R) (exp (t n)*L) +
      (exp (t n)*L) * stripGap (planeEntropy ν) (2*(exp (t n)*R)-exp (t n)*e)) :
    z ≤ L * ((b+C)/R) := by
  have hR := he.trans hr
  have h : z*R/L-C ≤ b := by
    apply hf (L/R) (div_pos hL hR)
    filter_upwards [hz, hc.2 (tendsto_exp_atTop.comp ht) he hr] with n hn hs
    simp only [Function.comp_apply] at hs
    rw [latticeSecant,exp_add,exp_log hR,
      show L/R * (exp (t n)*R) = exp (t n)*L by field_simp]
    rw [div_div_eq_mul_div,sub_le_iff_le_add]
    have hs' := (le_div_iff₀ hR).mp hs
    rw [div_le_iff₀ hL]
    rw [add_mul,div_mul_cancel₀ _ hL.ne']
    linarith only [mul_le_mul_of_nonneg_right hs' hL.le,mul_lt_mul_of_pos_right hn hR]
  rw [← mul_div_assoc,le_div_iff₀ hR]
  rw [sub_le_iff_le_add,div_le_iff₀ hL,mul_comm _ L] at h
  exact h

namespace Selection.FiniteArm

def secantFee (g : ℝ → ℝ) (R : ℝ) := g (log R) / R

theorem SecantBound.buffered (hμ : IsSubsequentialScalingLimit ν p (fun n => exp (-t n)) μ)
    (D : Records μ) (ht : Tendsto t atTop atTop) (hc : Isolated.StripConstant ν C)
    (hf : SecantBound ν t (log R) (g (log R))) :
    Buffered (vacuum globalGerm μ.toMeasure) D.net R (secantFee (fun s => g s+C) R) := by
  intro L m d e X Y A B₁ B hL hm hd he hr hsq hX hY hA han h₁ hn hB hb
    hxy hy₁ h₁b hx h₀ hi hu hp
  have hx₀ := hx.trans ((slice_subset hd).trans (Pulse.shallow_inside hm hr))
  have hy := hb.subset (subset_closure.trans (hy₁.trans (subset_closure.trans h₁b)))
  have hx' := hy.subset (subset_closure.trans hxy)
  have hN : Tendsto (fun n => exp (t n)) atTop atTop := tendsto_exp_atTop.comp ht
  apply le_of_forall_lt_imp_le_of_dense
  intro z hz
  apply hc.secant ht hL he hr hf
  have ha : ∀ᶠ n in atTop, exp (-t n) = (exp (t n))⁻¹ := Eventually.of_forall fun n => exp_neg _
  filter_upwards [Isolated.transfer_of_tail D hμ hN ha hX hx' hY hy
    (open_capWindow _ _) (window_cap R L).bounded hA han h₁ hn hB hb hxy hy₁ h₁b
    hx₀ h₀ hi (Isolated.smallTail_open ν hN B hB hb) hz] with n hn
  exact hn.trans_le (eraseCost_magnify_finite (planeStripEntropy ν) (Isolated.stripRate_bdd ν)
    (exp_pos _) hL hm hd he hr hsq ⟨hX.measurableSet,hx'⟩ ⟨hB.measurableSet,hb⟩
    (subset_closure.trans hx) hu (subset_closure.trans (hx₀.trans hi)) hp)

theorem adjacent_of_secant (hμ : IsSubsequentialScalingLimit ν p (fun n => exp (-t n)) μ)
    (D : Records μ) (ht : Tendsto t atTop atTop) (hc : Isolated.StripConstant ν C)
    (hf : ∀ᵐ s, SecantBound ν t s (g s)) :
    ∀ᵐ R ∂volume.restrict (Ioi (0:ℝ)),
      Adjacent (vacuum globalGerm μ.toMeasure) D.net R (secantFee (fun s => g s+C) R) := by
  let := space_separable globalGerm μ.toMeasure
  have hh : ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), SecantBound ν t (log r) (g (log r)) :=
    log_quasiMeasurePreserving.tendsto_ae.eventually hf
  filter_upwards [ae_graph_neighbors (secantFee (fun s => g s+C)) hh] with r hr
  apply adjacent_of_buffered (g := secantFee (fun s => g s+C))
    (PulseWord.Algebra.vacuum (norm_vacuum globalGerm μ.toMeasure))
    (D.local_of_limit (ν := ν) hμ) (D.rigid_of_limit (ν := ν) hμ)
    (D.circleCover_of_limit (ν := ν) hμ 1)
    (fun _ _ => Isolated.finite D hμ) (Isolated.openLimit D hμ)
  intro κ hκ
  obtain ⟨S,hs,hp,he,hg⟩ := (hr κ hκ).1
  exact ⟨S,hs,hp,SecantBound.buffered hμ D ht hc he,hg⟩

end Selection.FiniteArm
end UniqueCFT
end
