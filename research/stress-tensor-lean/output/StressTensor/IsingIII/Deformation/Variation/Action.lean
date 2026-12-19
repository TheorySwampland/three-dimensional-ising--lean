module

public import StressTensor.IsingIII.Deformation.Variation.Weight
public import StressTensor.IsingIII.Deformation.Main
public import StressTensor.IsingIII.Deformation.Variation.Jacobian

/-! The path of compactly supported tests realizes the finite weighted
pullback. Its entire support lies in the union of the input support
and the support of the velocity. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Deformation.Variation.Motion

open Filter QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open Strain (velocity)
open scoped Topology ContDiff

variable {v : Fin 3 → RealTest} (B : Motion v)

/-- The density-weighted inverse motion on a compact magnetic test. -/
def act (Δ t : ℝ) (f : RealTest) (hf : HasCompactSupport ⇑f) : RealTest :=
  let hc : HasCompactSupport (B.evaluate Δ t f) := (hf.comp_homeomorph (B.φ t)).mul_left
  let hd : ContDiff ℝ ∞ (B.evaluate Δ t f) :=
    ((B.weight_smooth Δ).mul ((f.smooth ⊤).comp B.smooth)).comp
      (contDiff_const.prodMk contDiff_id)
  hc.toSchwartzMap hd

theorem act_apply (Δ t : ℝ) (f : RealTest) (hf : HasCompactSupport ⇑f) (x : Point 2) :
    B.act Δ t f hf x = B.evaluate Δ t f x := rfl

theorem act_zero (Δ : ℝ) (f : RealTest) (hf : HasCompactSupport ⇑f) :
    B.act Δ 0 f hf = f := by
  apply SchwartzMap.ext
  intro x
  rw [act_apply, evaluate, B.zero, weight_zero, one_mul]

theorem act_smooth (Δ : ℝ) (f : RealTest) (hf : HasCompactSupport ⇑f) :
    ContDiff ℝ ∞ (fun z : ℝ × Point 2 => B.act Δ z.1 f hf z.2) :=
  (B.weight_smooth Δ).mul ((f.smooth ⊤).comp B.smooth)

theorem act_deriv (Δ : ℝ) {t : ℝ} (ht : |t| < B.r) (f : RealTest)
    (hf : HasCompactSupport ⇑f) (x : Point 2) :
    HasDerivAt (fun s => B.act Δ s f hf x) (wardTest Δ v (B.act Δ t f hf) x) t :=
  B.evaluate_deriv Δ ht f _ (B.act_apply Δ t f hf) x

/-- A common compact set controls the entire path, including the time cutoff. -/
theorem act_support (hv : IsCompactFamily v) (Δ : ℝ) (f : RealTest)
    (hf : HasCompactSupport ⇑f) :
    ∃ K : Set (Point 2), IsCompact K ∧ ∀ t, tsupport ⇑(B.act Δ t f hf) ⊆ K := by
  have hc : IsCompact (tsupport ⇑f ∪ ⋃ i, tsupport ⇑(v i)) :=
    hf.isCompact.union (isCompact_iUnion fun i => hv i)
  refine ⟨_,hc,fun t => closure_minimal ?_ hc.isClosed⟩
  intro x hx
  by_contra h
  have hvx : velocity v x = 0 := by
    funext i
    exact image_eq_zero_of_notMem_tsupport (f := ⇑(v i))
      (fun hi => h (Or.inr (Set.mem_iUnion.mpr ⟨i,hi⟩)))
  have hfx : f x = 0 := image_eq_zero_of_notMem_tsupport (fun hi => h (Or.inl hi))
  exact hx (by rw [act_apply, evaluate, B.fixed t x hvx, hfx, mul_zero])

/-- Express the same path in the finite-deformation convention. Its
multiplier compensates for the absolute Jacobian already in the pullback. -/
def «change» (Δ t : ℝ) : Change where
  φ := (B.φ t).symm
  a := fun x => B.weight Δ t ((B.φ t).symm x) / B.jac t ((B.φ t).symm x)
  smooth := B.inverse t
  inverse := B.smooth_time t
  amplitude := ((B.weight_smooth Δ).div B.jac_smooth (fun z => (B.jac_pos z.1 z.2).ne')).comp
    (contDiff_const.prodMk (B.inverse t))
  positive := fun _ => div_pos (B.weight_pos _ _ _) (B.jac_pos _ _)

theorem pulls_act (Δ t : ℝ) (f : RealTest) (hf : HasCompactSupport ⇑f) :
    (B.change Δ t).Pulls f (B.act Δ t f hf) := by
  intro y
  change B.weight Δ t y * f (B.φ t y) =
    (B.weight Δ t ((B.φ t).symm (B.φ t y)) / B.jac t ((B.φ t).symm (B.φ t y)) *
      B.jac t y) * f (B.φ t y)
  rw [Homeomorph.symm_apply_apply, div_mul_cancel₀ _ (B.jac_pos _ _).ne']

end StressTensor.IsingIII.Deformation.Variation.Motion
end
