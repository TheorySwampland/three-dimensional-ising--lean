module

public import UniqueCFT.Lattice.Report.Arc.LayerUnique
public import UniqueCFT.Lattice.Report.Arc.Connection
public import UniqueCFT.Lattice.Report.Null.Extension

/-! An absolutely summable family of density correlations defines a
continuous functional on rapidly localized observables. It suffices
to bound each coefficient on elementary tensors. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Arc

open QFTModel.Ising3D Null Radial
open scoped TensorProduct Classical

variable {A B : Type} [CommRing A] [Algebra ℝ A] [CommRing B] [Algebra ℝ B]
    {Y : Type}

open TensorProduct

def MeanContinuous (ℓ : Local B Y →ₗ[B] B) : Prop :=
  let _ := localTopology Y
  ∀ c : B, ∀ l : B →ₗ[ℝ] ℝ, Continuous (fun f : ↥(localized Y) => l (ℓ (c ⊗ₜ[ℝ] f)))

def meanToMark (ℓ : Local B Y →ₗ[B] B) : Local B Y →ₗ[B] Mark B ℝ :=
  (AlgebraTensorModule.rid ℝ B B).symm.toLinearMap.comp ℓ

def markToMean (l : B →ₗ[ℝ] ℝ) : Mark B ℝ →ₗ[ℝ] ℝ :=
  l.comp ((AlgebraTensorModule.rid ℝ B B).toLinearMap.restrictScalars ℝ)

@[simp] theorem markToMean_apply (l : B →ₗ[ℝ] ℝ) (ℓ : Local B Y →ₗ[B] B) (J : Local B Y) :
    markToMean l (meanToMark ℓ J) = l (ℓ J) := by
  simp [markToMean,meanToMark]

theorem MeanContinuous.scalar {ℓ : Local B Y →ₗ[B] B} (h : MeanContinuous ℓ) :
    let _ := localTopology Y
    ScalarRead (meanToMark ℓ) := by
  intro _ c l
  exact h c (l.comp ((AlgebraTensorModule.rid ℝ B B).symm.toLinearMap.restrictScalars ℝ))

def Susceptible (ℓ : Local B Y →ₗ[B] B) (V : Local B Y) : Prop :=
  ∀ (l : B →ₗ[ℝ] ℝ) (c : B), ∃ (p : ℕ) (C : ℝ), ∀ f : ↥(localized Y),
    Summable (fun i : Site => l (ℓ (prod B Y (c ⊗ₜ[ℝ] f) (shiftA B Y i V)))) ∧
    (∑' i : Site, |l (ℓ (prod B Y (c ⊗ₜ[ℝ] f) (shiftA B Y i V)))|) ≤ C * gauge p f

namespace Susceptible

variable {ℓ : Local B Y →ₗ[B] B} {V : Local B Y} (h : Susceptible ℓ V)
    (l : B →ₗ[ℝ] ℝ)

include h in
theorem summable (J : Local B Y) :
    Summable (fun i : Site => l (ℓ (prod B Y J (shiftA B Y i V)))) := by
  induction J using TensorProduct.inductionOn with
  | tmul c f =>
    obtain ⟨_,_,hh⟩ := h l c
    exact (hh f).1
  | add x y hx hy =>
    simp only [map_add,LinearMap.add_apply]
    exact hx.add hy

def action (h : Susceptible ℓ V) (l : B →ₗ[ℝ] ℝ) : Local B Y →ₗ[ℝ] ℝ where
  toFun J := ∑' i, l (ℓ (prod B Y J (shiftA B Y i V)))
  map_add' J K := by
    simp only [map_add,LinearMap.add_apply]
    exact (h.summable l J).tsum_add (h.summable l K)
  map_smul' r J := by
    simp only [LinearMap.map_smul_of_tower,LinearMap.smul_apply,map_smul,smul_eq_mul,
      RingHom.id_apply,tsum_mul_left]

theorem action_apply (J : Local B Y) :
    h.action l J = ∑' i, l (ℓ (prod B Y J (shiftA B Y i V))) := rfl

theorem continuous : ScalarContinuous (h.action l) := by
  let _ := localTopology Y
  intro c
  let L := (h.action l).comp (TensorProduct.mk ℝ B ↥(localized Y) c)
  obtain ⟨p,C,hc⟩ := h l c
  refine WithSeminorms.continuous_real_rng (local_withSeminorms Y) L
    ⟨{p},⟨max C 0,le_max_right _ _⟩,fun f => ?_⟩
  rw [Finset.sup_singleton]
  change h.action l (c ⊗ₜ[ℝ] f) ≤ max C 0 * gauge p f
  rw [action_apply]
  exact ((h.summable l _).tsum_le_tsum (fun _ => le_abs_self _) (hc f).1.abs).trans
    ((hc f).2.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (apply_nonneg _ _)))

end Susceptible

end UniqueCFT.Report.Arc
end
