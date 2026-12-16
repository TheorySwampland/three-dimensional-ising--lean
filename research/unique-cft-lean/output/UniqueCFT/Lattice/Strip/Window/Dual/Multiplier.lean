module

public import UniqueCFT.Lattice.Strip.Window.Dual.Model
public import UniqueCFT.Lattice.Strip.Window.ActualExterior
public import UniqueCFT.Lattice.Strip.Window.Single.Generated
import Mathlib.Tactic.Ring

/-! Pairing the physical one-sided multipliers yields exactly the
reading on the actual two-sample coupling. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.StripWindow.Germ

open Entropy Entropy.Kosaki QFTModel.Ising3D MeasureTheory Filter
open UniqueCFT.Transfer (germSpace)
open scoped RealInnerProductSpace Topology

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    (r : UniqueCFT.Transfer.Realization ν p a μ)

theorem embed_tensor (x y : Single.Plane μ) :
    embed (Coupling.limit_law μ) (germSpace μ Set.univ) ((tensor μ).pair x y) =
      productVector (Single.embed μ x) (Single.embed μ y) :=
  productVector_comp (Coupling.limit_law μ) (Coupling.limit_law μ) x.val y.val

theorem act_of_reads {f g : TemperedField → ℝ}
    (hf : Measurable[Coupling.globalGerm] f) (hg : Measurable[Coupling.globalGerm] g)
    (hb : ∃ C : ℝ, ∀ᵐ x ∂μ.toMeasure, |f x| ≤ C)
    (hc : ∃ C : ℝ, ∀ᵐ x ∂μ.toMeasure, |g x| ≤ C)
    {Z : Plane μ →L[ℝ] Plane μ} (hZ : Reads f g Z) :
    (tensor μ).act (Single.multiply hf hb) (Single.multiply hg hc) = Z := by
  apply (tensor μ).ext_act
  intro x y
  apply (embed (Coupling.limit_law μ) (germSpace μ Set.univ)).injective
  rw [TensorModel.act_pair, embed_tensor]
  have he := hZ ((tensor μ).pair x y)
  rw [embed_tensor] at he
  apply Lp.ext
  filter_upwards [he, productVector_ae (Single.embed μ x) (Single.embed μ y),
    productVector_ae_of (Single.multiply_embed hf hb x) (Single.multiply_embed hg hc y)]
    with z hz h₁ h₂
  rw [hz,h₁,h₂]
  ring

theorem reads_act {f g : TemperedField → ℝ}
    (hf : Measurable[Coupling.globalGerm] f) (hg : Measurable[Coupling.globalGerm] g)
    (hb : ∃ C : ℝ, ∀ᵐ x ∂μ.toMeasure, |f x| ≤ C)
    (hc : ∃ C : ℝ, ∀ᵐ x ∂μ.toMeasure, |g x| ≤ C) :
    Reads f g ((tensor μ).act (Single.multiply hf hb) (Single.multiply hg hc)) := by
  obtain ⟨Z,hZ⟩ := multiplier (Coupling.limit_law μ) (Coupling.localGerm_le Set.univ) hf hg hb hc
  rw [act_of_reads hf hg hb hc (Z := Z) hZ]
  exact hZ

theorem multiply_one (μ : FieldLaw) :
    Single.multiply (g := fun _ => 1) measurable_const
      (μ := μ) ⟨1, .of_forall fun _ => by simp⟩ = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  apply Lp.ext
  simpa only [one_mul] using! Single.multiply_ae (g := fun _ => 1) measurable_const
    ⟨1, .of_forall fun _ => by simp⟩ x

theorem localMultiplier_eq (u v : Option Planar.Patch) :
    localMultiplier r u v =
      (tensor μ).act (Single.multiply (Side.root_measurable r u) (Side.root_bound r u))
        (Single.multiply (Side.root_measurable r v) (Side.root_bound r v)) :=
  (act_of_reads _ _ _ _ (Z := localMultiplier r u v) (localMultiplier_apply r u v)).symm

theorem empty_correction :
    Single.multiply (Side.root_measurable r none) (Side.root_bound r none) = 1 := by
  apply ContinuousLinearMap.ext
  intro x
  apply Subtype.ext
  apply Lp.ext
  simpa only [Side.root, Side.density, Option.elim_none, inv_one, Real.sqrt_one, one_mul] using!
    Single.multiply_ae (Side.root_measurable r none) (Side.root_bound r none) x

theorem correction_eq (u : Planar.Patch) :
    Single.multiply (Side.root_measurable r (some u)) (Side.root_bound r (some u)) =
      Single.correction r u := rfl

end UniqueCFT.StripWindow.Germ
end

