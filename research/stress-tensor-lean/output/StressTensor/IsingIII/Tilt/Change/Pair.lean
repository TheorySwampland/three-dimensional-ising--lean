module

public import StressTensor.IsingIII.Tilt.Change.Analytic
public import StressTensor.IsingIII.Tilt.Prefix.Main
public import StressTensor.IsingIII.Tilt.Polarization.Main

/-! The two magnetic insertions and the polarized stress use the same
expansion of the background. A tensor prefix transforms in both indices
before the inverse Wick factors are applied. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Tilt

open Filter QFTInfra.Foundation QFTInfra.Foundation.Minkowski
open QFTInfra.WightmanAxiom (JointField JointDistribution JointSpectralSupport)
open scoped Topology InnerProductSpace

open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime (ExtendsStress IsContinuation SeparatedKernel)
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime.OperatorProduct (pair polarized)

variable {H Λ : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {J : JointField 2 H Λ} {W : JointDistribution 2 Λ} {n : ℕ} {l : Fin n → Λ}
    {v : Circle}
variable {U : ℝ → H ≃ₗᵢ[ℂ] H} {s : Fin n → Channel Λ} {K : SeparatedKernel Λ}
    {σ : Λ} {τ : JointField.TensorLabel 2 Λ}

theorem rotate_cons (v : Circle) (t : ℝ) (p : Point 2) (x : Config 2 n) :
    rotate v t ∘ Fin.cons p x = Fin.cons (rotate v t p) (rotate v t ∘ x) := by
  funext i
  cases i using Fin.cases <;> rfl

private theorem evaluate_mul (s : Fin n → Channel Λ) (z c : ℂ) (f : (Fin n → Λ) → ℂ) :
    c * evaluate s z f = evaluate s z (fun k => c * f k) := by
  rw [evaluate, evaluate, Finset.mul_sum]
  exact Finset.sum_congr rfl fun _ _ => mul_left_comm _ _ _

theorem Action.pair_rotation (ha : Action J v U l s) (hr : J.Represents W) (hs : JointSpectralSupport W)
    (hp : ∀ t, J.Preserves (U t)) (hK : IsContinuation W K)
    (hσ : ∀ t, J.TransformsScalar (U t) (L v t) σ) (Δ : ℝ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ (x : Config 2 n) (p e : Point 2) (r : ℝ),
      Function.Injective (Fin.cons (p + (r/2) • e) (Fin.cons (p - (r/2) • e) x)) →
      pair Δ K σ l x p e r = evaluate s ((t : ℂ) * Complex.I)
        (fun k => pair Δ K σ k (rotate v t ∘ x) (rotate v t p) (rotate v t e) r) := by
  have hc (t : ℝ) : Transforms J (U t) (L v t) σ (scalarChannel σ).k
      (fun b => (scalarChannel σ).d b t) := scalarChannel_transforms (hσ t)
  have he := ((ha.cons hc).cons hc).separated hr hs hp hK
  filter_upwards [he] with t ht x p e r hx
  unfold pair
  rw [ht _ hx, evaluate_scalar, evaluate_scalar, rotate_cons, rotate_cons, rotate_add_points,
    rotate_sub, rotate_smul, evaluate_mul]

theorem Action.polarized_rotation (ha : Action J v U l s) (hr : J.Represents W) (hs : JointSpectralSupport W)
    (hp : ∀ t, J.Preserves (U t)) (hK : IsContinuation W K)
    (hτ : ∀ t, J.TransformsTensor (U t) (L v t) τ) :
    ∀ᶠ t : ℝ in 𝓝 0, ∀ (x : Config 2 n) (p e : Point 2), Function.Injective (Fin.cons p x) →
      polarized K τ l x p e = evaluate s ((t : ℂ) * Complex.I)
        (fun k => polarized K τ k (rotate v t ∘ x) (rotate v t p) (rotate v t e)) := by
  have hc (i j : Fin 3) (t : ℝ) :
      Transforms J (U t) (L v t) (τ i j) (tensorChannel τ v i j).k
        (fun b => (tensorChannel τ v i j).d b t) := tensorChannel_transforms (hτ t) i j
  have he := eventually_all.mpr fun i => eventually_all.mpr fun j =>
    (ha.cons (hc i j)).separated hr hs hp hK
  filter_upwards [he] with t ht x p e hx
  refine polarized_of_components (k := fun (a : ∀ i, Fin (s i).m) i => (s i).k (a i))
    (c := fun a => ∏ i, (s i).d (a i) ((t : ℂ) * Complex.I)) (v := v) (t := t) ?_ e
  intro i j
  rw [ht i j _ hx, evaluate_tensor, rotate_cons]
  rfl

end StressTensor.IsingIII.Tilt
end
