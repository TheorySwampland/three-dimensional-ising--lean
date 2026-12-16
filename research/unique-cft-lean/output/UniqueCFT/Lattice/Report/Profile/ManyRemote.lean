module

public import UniqueCFT.Lattice.Report.Profile.ManyTail
public import UniqueCFT.Analysis.Rigidity.Profile.RemotePower
public import UniqueCFT.Analysis.Rigidity.Profile.RemoteTail
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith

/-! A strict extra power of decay of the terminal lattice mark
survives the joint continuum limit on separated compact sets. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Profile

open QFTModel.Ising3D Arc Null Rigidity.Profile
open Arc.Far
open scoped Classical TensorProduct

set_option synthInstance.maxSize 4096
set_option maxHeartbeats 700000

variable {B Y : Type} [CommRing B] [Algebra ℝ B] [FiniteDimensional ℝ B]
    {ι : Type*} [Fintype ι] [DecidableEq ι] [Nontrivial ι] {ℓ : Local B Y →ₗ[B] B}
    {V : Option ι → Type*} [∀ i, NormedAddCommGroup (V i)] [∀ i, NormedSpace ℝ (V i)]
    [∀ i, FiniteDimensional ℝ (V i)]
    {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] [FiniteDimensional ℝ Z]
    [CompleteSpace Z]
    {b : ℕ} {d : ℝ} {f : Grid (Option ι × Fin 3) → ContinuousMultilinearMap ℝ V Z}
    {C : ContinuousMultilinearMap ℝ V Z ≃L[ℝ] ContinuousMultilinearMap ℝ V Z}
    {S : Set (Config ι)}

theorem many_remote (hℓ : MeanContinuous ℓ) (π : B →ₗ[ℝ] Z) (J : ∀ i, V i →ₗ[ℝ] Local B Y)
    (hf : ∀ x v, f x v = π (ℓ (bundle (fun i => shiftA B Y (placeGrid x i) (J i (v i))))))
    (ht : ∀ v : V none, ∀ X l, Beyond d (fun z : Site =>
      (l : B →ₗ[ℝ] ℝ) (ℓ (prod B Y X (shiftA B Y z (J none v))))))
    (h : Scheme b (separation (Option ι)) C f) (hd : 0 < d)
    (hS : IsCompact S) (hδ : S ⊆ (separation ι).region) :
    ∃ c R M : ℝ, 0 < c ∧ 0 ≤ M ∧ ∀ x ∈ S, ∀ z : Vector, R < ‖z‖ →
      ‖Rigidity.Profile.kernel b C f (extend x z)‖ ≤ M/‖z‖^(d+c) := by
  obtain ⟨r,hr,q,K,hK,hu⟩ := many_tail hℓ π J hf ht
  have he : 0 < r-d := sub_pos.mpr hr
  have hh := remote_power (f := f) (q := q) C h.base (hd.trans hr) hK hu
  obtain ⟨R,M,_,hM,hf'⟩ := h.remote hS hδ hd he (by rw [show d + (r-d) = r by linarith]; exact hh)
  exact ⟨(r-d)/2,R,M,half_pos he,hM,hf'⟩

end UniqueCFT.Report.Profile
end
