module

public import UniqueCFT.Model.FiniteArm.Price
public import UniqueCFT.Model.IsolatedNeighbor
public import UniqueCFT.Lattice.Isolated.Transfer
public import UniqueCFT.Lattice.Planar.Physical
public import UniqueCFT.Entropy.Isolated.FiniteAdjacent
public import UniqueCFT.Conformal.WordVacuum

/-! Fixed-length prices for the actual magnetic record net. Each
approximation uses one of a countable family of positive relative
lengths. The radius and the numerical charge are approximated together. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.FiniteArm

open Entropy Entropy.Isolated Entropy.Planar Geometry.Pulse Filter Set MeasureTheory Real
open Coupling (globalGerm)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open scoped ENNReal

variable {ν : CriticalState} {φ : NormalizationTest} {t : ℕ → ℝ} {μ : FieldLaw}
    {α p γ B D C r : ℝ}
    (hμ : IsSubsequentialScalingLimit ν φ (fun i => exp (-(t i))) μ)
    (M : Records μ) (ht : Tendsto t atTop atTop) (hc : Isolated.StripConstant ν C)

include hμ ht hc

theorem finite_buffered (j : ℕ) (hf : secantEnvelope ν t (dyadic j) (log r) ≠ ⊤) :
    FiniteBuffered (vacuum globalGerm μ.toMeasure) M.net j r (windowFee ν t C j r) := by
  intro L m d e X Y A B₁ B hL hm hd he hr hsq hX hY hA han h₁ hn hB hb
    hxy hy₁ h₁b hx h₀ hi hu hp
  have hx₀ := hx.trans ((slice_subset hd).trans (Pulse.shallow_inside hm hr))
  have hy := hb.subset (subset_closure.trans (hy₁.trans (subset_closure.trans h₁b)))
  have hx' := hy.subset (subset_closure.trans hxy)
  have hN : Tendsto (fun n => exp (t n)) atTop atTop := tendsto_exp_atTop.comp ht
  apply le_of_forall_lt_imp_le_of_dense
  intro z hz
  apply rate_at_secant hc ht hL he hr j hf
  have ha : ∀ᶠ n in atTop, exp (-t n) = (exp (t n))⁻¹ := Eventually.of_forall fun _ => exp_neg _
  filter_upwards [Isolated.transfer M hμ hN ha hX hx' hY hy (open_capWindow _ _)
    (window_cap r L).bounded hA han h₁ hn hB hb hxy hy₁ h₁b hx₀ h₀ hi hz] with n hn
  exact hn.trans_le (eraseCost_magnify_finite (planeStripEntropy ν) (Isolated.stripRate_bdd ν)
    (exp_pos _) hL hm hd he hr hsq ⟨hX.measurableSet,hx'⟩ ⟨hB.measurableSet,hb⟩
    (subset_closure.trans hx) hu (subset_closure.trans (hx₀.trans hi)) hp)

theorem PolygonMean.adjacent (h : PolygonMean ν α p γ B)
    (hα : 0 < α) (hB : 0 ≤ B) (hD : 0 ≤ D)
    (hb : ∀ i, baseReading ν α p (t i) ≤ D) :
    ∀ᵐ r ∂volume.restrict (Ioi (0:ℝ)), ∀ j,
      FiniteAdjacent (vacuum globalGerm μ.toMeasure) M.net j r (windowFee ν t C j r) := by
  let := space_separable globalGerm μ.toMeasure
  apply ae_all_iff.mpr
  intro j
  have hf := (h.envelope hα hB hD hb (dyadic_pos j) (dyadic_one j)).1
  filter_upwards [ae_graph_neighbors (windowFee ν t C j)
    (log_quasiMeasurePreserving.tendsto_ae.eventually hf)] with r hr
  apply finiteAdjacent_of_buffered (PulseWord.Algebra.vacuum (norm_vacuum globalGerm μ.toMeasure))
    (M.local_of_limit (ν := ν) hμ) (M.rigid_of_limit (ν := ν) hμ)
    (M.circleCover_of_limit (ν := ν) hμ 1)
    (fun _ _ => Isolated.finite M hμ) (Isolated.openLimit M hμ)
  intro κ hκ
  obtain ⟨S,hs,hp,he,hg⟩ := (hr κ hκ).1
  exact ⟨S,hs,hp,finite_buffered hμ M ht hc j he,hg⟩

end UniqueCFT.Selection.FiniteArm
end
