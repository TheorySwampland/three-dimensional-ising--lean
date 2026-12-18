module

public import StressTensor.Mirror.Equivariance
public import UniqueCFT.Lattice.Mirror.Translate

/-! Exact translation of finite magnetic readings and of their
conditional predictions, in the original critical spin law. -/

@[expose] public section
noncomputable section
namespace StressTensor.KernelScale

open MeasureTheory QFTModel.Ising3D
open UniqueCFT.Entropy UniqueCFT.Mixing
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open StressTensor.Mirror (reading reading_ae local_ext)

variable {S W : Finset Site} {F G : SpinConfiguration → ℝ}

theorem shift_recordPrediction (ν : CriticalState) (o : Site) (T : Finset Site)
    (hF : SpinLocal S F) :
    shiftReading o (recordPrediction ν.val S T F) =
      recordPrediction ν.val (translate o S) (translate o T) (shiftReading o F) := by
  have hp := recordPrediction_local ν.val S T F
  apply local_ext ν (hp.shift o) (recordPrediction_local _ _ _ _)
  intro H hH
  have hh : SpinLocal T (shiftReading (-o) H) := by
    apply (hH.shift (-o)).mono
    intro x hx
    simpa only [mem_translate, sub_neg_eq_add, add_sub_cancel_right] using hx
  have hc : shiftReading o (shiftReading (-o) H) = H := by
    funext σ
    simp [shiftReading, add_assoc]
  have he {R : Finset Site} {K : SpinConfiguration → ℝ} (hk : SpinLocal R K) :
      (∫ σ, shiftReading o K σ * H σ ∂ν.val.toMeasure) =
        ∫ σ, K σ * shiftReading (-o) H σ ∂ν.val.toMeasure := by
    have ht := (hk.product hh).integral_translate ν o
    change (∫ σ, shiftReading o K σ * shiftReading o (shiftReading (-o) H) σ
      ∂ν.val.toMeasure) = _ at ht
    rwa [hc] at ht
  rw [recordPrediction_pair ν.val (hF.shift o) hH, he hp, he hF,
    recordPrediction_pair ν.val hF hh]

theorem reading_dist (ν : CriticalState) (hF : SpinLocal S F) (hG : SpinLocal W G) :
    dist (reading ν hF) (reading ν hG) ^ 2 = ∫ σ, (F σ - G σ)^2 ∂ν.val.toMeasure := by
  rw [dist_eq_norm, ← real_inner_self_eq_norm_sq, L2.inner_def]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub (reading ν hF) (reading ν hG), reading_ae ν hF, reading_ae ν hG]
    with σ h h₁ h₂
  rw [h, Pi.sub_apply, h₁, h₂, Real.inner_apply, sq]

theorem shift_dist (ν : CriticalState) (o : Site) (hF : SpinLocal S F) (hG : SpinLocal W G) :
    dist (reading ν (hF.shift o)) (reading ν (hG.shift o)) =
      dist (reading ν hF) (reading ν hG) := by
  have hs : SpinLocal (S ∪ W) (fun σ => (F σ - G σ)^2) :=
    fun σ τ h => by
      simp only [(hF.mono Finset.subset_union_left) σ τ h, (hG.mono Finset.subset_union_right) σ τ h]
  apply (sq_eq_sq₀ dist_nonneg dist_nonneg).mp
  rw [reading_dist, reading_dist]
  exact hs.integral_translate ν o

end StressTensor.KernelScale
end
