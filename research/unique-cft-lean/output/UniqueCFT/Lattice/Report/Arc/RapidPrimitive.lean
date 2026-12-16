module

public import UniqueCFT.Lattice.Report.Arc.OrderedPath
public import UniqueCFT.Lattice.Report.Arc.Symmetric
public import UniqueCFT.Lattice.Report.Arc.Ratio

/-! Equality of the resampling ratios implies the same divergence
identities even for rapid, non-exponential density representatives. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null TensorProduct
open scoped TensorProduct Classical

variable {B Y : Type} [CommRing B] [Algebra ℝ B]

variable [FiniteDimensional ℝ B] {a : Y}
    {W : B ⊗[ℝ] ↥(localized Y)}

theorem RapidZero.path (h : RapidZero a W) :
    ∃ c : B, ∃ Z, W - c • unit B Y = divergence Z := by
  let e := Module.finBasis ℝ B
  let F := fun j => coefficient (e.coord j) W
  have hp (j) : ∃ Z : Fin 3 → ↥(localized Y), F j - (F j).val (fun _ => a) • one Y =
      ∑ i, (shiftMap Y (axis i) (Z i) - Z i) := by
    exact Path.rapid_primitive (F j) a (h (e.coord j))
  choose G hG using hp
  let c j := (F j).val (fun _ => a) • e j
  let Z i := ∑ j, e j ⊗ₜ[ℝ] G j i
  refine ⟨∑ j, c j,Z,?_⟩
  have hh : W - (∑ j, c j) • unit B Y =
      ∑ j, e j ⊗ₜ[ℝ] (F j - (F j).val (fun _ => a) • one Y) := by
    simp only [tmul_sub,← smul_tmul,Finset.sum_sub_distrib]
    rw [show (∑ j, e j ⊗ₜ[ℝ] F j) = W from reassemble e W,unit,smul_tmul',
      smul_eq_mul,mul_one,sum_tmul]
  rw [hh]
  simp only [hG,tmul_sum,tmul_sub,divergence,delta,Z,map_sum,shift_tmul,
    ← Finset.sum_sub_distrib]
  exact Finset.sum_comm

theorem RapidZero.divergence (h : RapidZero a W)
    (ℓ : (B ⊗[ℝ] ↥(localized Y)) →ₗ[B] B) (h1 : ℓ (unit B Y) = 1)
    (ht : ∀ i X, ℓ (shiftA B Y i X) = ℓ X) (hW : ℓ W = 0) :
    ∃ Z, W = Arc.divergence Z := by
  obtain ⟨c,Z,hZ⟩ := h.path
  have hc := congrArg ℓ hZ
  rw [map_sub,map_smul,h1,hW,smul_eq_mul,mul_one,mean_divergence ℓ ht,
    zero_sub,neg_eq_zero] at hc
  rw [hc,zero_smul,sub_zero] at hZ
  exact ⟨Z,hZ⟩

theorem RapidZero.symmetric (h : RapidZero a W)
    (ℓ : (B ⊗[ℝ] ↥(localized Y)) →ₗ[B] B) (h1 : ℓ (unit B Y) = 1)
    (ht : ∀ i X, ℓ (shiftA B Y i X) = ℓ X) (hW : ℓ W = 0)
    {φ ψ : Y → Y} (hφ : Function.Involutive φ) (hψ : Function.Involutive ψ)
    (hcom : Function.Commute ψ φ) (hP : ∀ X, ℓ ((tableInvert ψ).baseChange B X) = ℓ X)
    (hS : (tableSpin φ).baseChange B W = W) (hI : (tableInvert ψ).baseChange B W = W) :
    ∃ Z U : Fin 3 → B ⊗[ℝ] ↥(localized Y),
      W = (∑ i, (delta i (Z i) + (delta i (U i) - (U i - shiftA B Y (-axis i) (U i))))) ∧
      ∀ i, ℓ (Z i) = 0 ∧ ℓ (U i) = 0 ∧ (tableSpin φ).baseChange B (Z i) = Z i ∧
        (tableSpin φ).baseChange B (U i) = U i ∧ (tableInvert ψ).baseChange B (Z i) = -Z i := by
  exact symmetric_of_divergence (h.divergence ℓ h1 ht hW) ℓ h1 hφ hψ hcom hP hS hI

end UniqueCFT.Report.Arc
end
