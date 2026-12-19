module

public import StressTensor.IsingIII.WardCharge.Conformal.Action

/-! A vanishing cutoff freezes the fusing slot and both endpoints of
its magnetic replacement. The derivatives then act on precisely the
same remaining positions. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.WardCharge.Conformal

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConformalCharge
open scoped Topology ContDiff

open MagneticPair

variable {k m : ℕ} {x : Config 2 k} {y : Config 2 m} {q e f : Point 2}
    {χ : RealTest} {g : Generator} {K : MixedKernel} {Δ c : ℝ} {r : ℝ}

private theorem drift_cons (g : Generator) (hq : χ q = 0) (x : Config 2 k) :
    (fun i => χ ((Fin.cons q x : Config 2 (k+1)) i) • ConformalCharge.velocity g ((Fin.cons q x : Config 2 (k+1)) i)) =
      (Fin.cons (0 : Point 2) (fun i => χ (x i) • ConformalCharge.velocity g (x i)) :
        Config 2 (k+1)) := by
  funext i
  cases i using Fin.cases with
  | zero => simp only [Fin.cons_zero, hq, zero_smul]
  | succ i => simp only [Fin.cons_succ]

/-- Freeze an exterior stress, differentiating in the other positions. -/
theorem head_drift (hK : IsSmoothOffDiagonal K) (hs : IsSeparated (Fin.cons q x) y)
    (hq : χ q = 0) (A : Fin k → Tensor) (B : Tensor) (g : Generator) :
    let F := fun z : Position k m => K (k+1) m (Fin.cons q z.1) z.2 (Fin.cons B A)
    DifferentiableAt ℝ F (x,y) ∧
      fderiv ℝ F (x,y) (drift g χ (x,y)) =
        fderiv ℝ (value K (Fin.cons B A)) (Fin.cons q x,y) (drift g χ (Fin.cons q x,y)) := by
  have ht := ((hasFDerivAt_const (𝕜 := ℝ) q (x,y)).finCons
    (F' := fun _ : Fin (k+1) => Point 2) hasFDerivAt_fst).prodMk hasFDerivAt_snd
  have hd := ((value_smooth hK hs (Fin.cons B A)).differentiableAt (by simp)).hasFDerivAt
  have h := hd.comp (x,y) ht
  refine ⟨h.differentiableAt, ?_⟩
  refine Eq.trans (congrArg (fun L : Position k m →L[ℝ] ℝ => L (drift g χ (x,y)))
    h.fderiv) ?_
  simp only [ContinuousLinearMap.comp_apply, drift, drift_cons g hq]
  rfl

/-- At positive separation the derivative of a pair is found by the
chain rule in the moving spectators alone. -/
theorem pair_drift (hK : IsSmoothOffDiagonal K) (hs : IsSeparated x (ends y q e r))
    (ha : χ (q + (r / 2) • e) = 0) (hb : χ (q - (r / 2) • e) = 0)
    (A : Fin k → Tensor) (g : Generator) (Δ : ℝ) :
    let F := fun z : Position k m => normalizedPair Δ K z.1 z.2 A q e r
    DifferentiableAt ℝ F (x,y) ∧
      fderiv ℝ F (x,y) (drift g χ (x,y)) = r ^ (2 * Δ) *
        fderiv ℝ (value K A) (x, ends y q e r) (drift g χ (x, ends y q e r)) := by
  have h₁ := (hasFDerivAt_const (𝕜 := ℝ) (q - (r / 2) • e) (x,y)).finCons
    (F' := fun _ : Fin (m+1) => Point 2) hasFDerivAt_snd
  have h₂ := (hasFDerivAt_const (𝕜 := ℝ) (q + (r / 2) • e) (x,y)).finCons
    (F' := fun _ : Fin (m+2) => Point 2) h₁
  have ht := hasFDerivAt_fst.prodMk h₂
  have hd := ((value_smooth hK hs A).differentiableAt (by simp)).hasFDerivAt
  have h := (hd.comp (x,y) ht).const_mul (r ^ (2 * Δ))
  refine ⟨h.differentiableAt, ?_⟩
  refine Eq.trans (congrArg (fun L : Position k m →L[ℝ] ℝ => L (drift g χ (x,y)))
    h.fderiv) ?_
  simp only [smul_apply, smul_eq_mul, ContinuousLinearMap.comp_apply, drift, ends,
    drift_cons g ha, drift_cons g hb]
  rfl

end StressTensor.IsingIII.WardCharge.Conformal
end
