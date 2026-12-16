module

public import UniqueCFT.Lattice.Report.Arc.Assemble
public import UniqueCFT.Lattice.Report.Arc.Parity
import Mathlib.Tactic.Abel

/-! Center and average the primitive without changing its divergence.
At an inversion-even density the bulk term can be written as a first
difference of odd primitives plus a second difference. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null
open scoped TensorProduct Classical

variable {B Y : Type} [CommRing B] [Algebra ℝ B] {φ ψ : Y → Y}
    {W : B ⊗[ℝ] ↥(localized Y)}

theorem centered_spin (ℓ : (B ⊗[ℝ] ↥(localized Y)) →ₗ[B] B) (h1 : ℓ (unit B Y) = 1)
    (hφ : Function.Involutive φ) (hS : (tableSpin φ).baseChange B W = W)
    (G : Fin 3 → B ⊗[ℝ] ↥(localized Y)) (hG : W = divergence G) :
    ∃ Z, W = divergence Z ∧ ∀ i, ℓ (Z i) = 0 ∧ (tableSpin φ).baseChange B (Z i) = Z i := by
  let A i := half B • (G i + (tableSpin φ).baseChange B (G i))
  let Z i := A i - ℓ (A i) • unit B Y
  have h (i) : delta i (Z i) =
      half B • (delta i (G i) + (tableSpin φ).baseChange B (delta i (G i))) := by
    simp only [Z,delta,map_sub,map_smul,shift_unit,sub_sub_sub_cancel_right,A,
      map_add,spin_shift,smul_sub,smul_add]
    abel
  refine ⟨Z,?_,fun i => ⟨?_,?_⟩⟩
  · rw [divergence]
    simp only [h,← Finset.smul_sum,Finset.sum_add_distrib,← map_sum]
    change W = half B • (divergence G + (tableSpin φ).baseChange B (divergence G))
    rw [← hG,hS,halve]
  · unfold Z
    rw [map_sub,map_smul ℓ (ℓ (A i)) (unit B Y),h1,smul_eq_mul,mul_one,sub_self]
  · have ha : (tableSpin φ).baseChange B (A i) = A i := by
      unfold A
      rw [map_smul,map_add,spin_twice hφ,add_comm]
    unfold Z
    rw [map_sub,ha,map_smul,spin_unit]

theorem averaged_delta (i : Fin 3) (X : B ⊗[ℝ] ↥(localized Y)) (ψ : Y → Y) :
    let P := (tableInvert ψ).baseChange B X
    let Z := half B • (X-P)
    let U := half B • P
    delta i Z + (delta i U - (U - shiftA B Y (-axis i) U)) =
      half B • (delta i X + (tableInvert ψ).baseChange B (delta i X)) := by
  dsimp only
  simp only [delta,map_sub,map_smul,invert_shift,smul_sub,smul_add]
  abel

theorem symmetric_of_divergence (h : ∃ Z, W = Arc.divergence Z)
    (ℓ : (B ⊗[ℝ] ↥(localized Y)) →ₗ[B] B) (h1 : ℓ (unit B Y) = 1)
    {φ ψ : Y → Y} (hφ : Function.Involutive φ) (hψ : Function.Involutive ψ)
    (hcom : Function.Commute ψ φ) (hP : ∀ X, ℓ ((tableInvert ψ).baseChange B X) = ℓ X)
    (hS : (tableSpin φ).baseChange B W = W) (hI : (tableInvert ψ).baseChange B W = W) :
    ∃ Z U : Fin 3 → B ⊗[ℝ] ↥(localized Y),
      W = (∑ i, (delta i (Z i) + (delta i (U i) - (U i - shiftA B Y (-axis i) (U i))))) ∧
      ∀ i, ℓ (Z i) = 0 ∧ ℓ (U i) = 0 ∧ (tableSpin φ).baseChange B (Z i) = Z i ∧
        (tableSpin φ).baseChange B (U i) = U i ∧ (tableInvert ψ).baseChange B (Z i) = -Z i := by
  obtain ⟨F,hF⟩ := h
  obtain ⟨G,hG,hg⟩ := centered_spin ℓ h1 hφ hS F hF
  let P i := (tableInvert ψ).baseChange B (G i)
  let Z i := half B • (G i - P i)
  let U i := half B • P i
  refine ⟨Z,U,?_,fun i => ?_⟩
  · have hh (i) : delta i (Z i) + (delta i (U i) - (U i - shiftA B Y (-axis i) (U i))) =
        half B • (delta i (G i) + (tableInvert ψ).baseChange B (delta i (G i))) :=
      averaged_delta i (G i) ψ
    simp only [hh,← Finset.smul_sum,Finset.sum_add_distrib,← map_sum]
    change W = half B • (Arc.divergence G + (tableInvert ψ).baseChange B (Arc.divergence G))
    rw [← hG,hI,halve]
  obtain ⟨h₀,he⟩ := hg i
  refine ⟨?_,?_,?_,?_,?_⟩
  · unfold Z P
    rw [map_smul,map_sub,hP,sub_self,smul_zero]
  · unfold U P
    rw [map_smul,hP,h₀,smul_zero]
  · unfold Z P
    rw [map_smul,map_sub,spin_invert hcom,he]
  · unfold U P
    rw [map_smul,spin_invert hcom,he]
  · unfold Z P
    rw [map_smul,map_sub,invert_twice hψ,smul_sub,smul_sub,neg_sub]

variable [FiniteDimensional ℝ B] [Fintype Y] {w : Radial.Weight} {a : Y}

theorem BracketZero.symmetric (h : BracketZero w a W)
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
