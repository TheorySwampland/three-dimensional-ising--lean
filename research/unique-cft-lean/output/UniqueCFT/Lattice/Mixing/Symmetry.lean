module

public import UniqueCFT.Lattice.Mixing.Projection
public import NonGaussianQFT.Deletion.DSSFieldUpdate

/-! Equivariance of boundary prediction, including global spin reversal. -/

@[expose] public section
noncomputable section

namespace UniqueCFT.Mixing

open scoped Classical
open ConstructiveQFT.Model.Ising3D.ScalingLimit
open UniqueCFT.Contact

variable {V : Type*} [Fintype V] (J : V → V → ℝ) (T : Finset V)
  (F : (V → Bool) → ℝ)

/-- A symmetry may act nontrivially on the values recorded on the
boundary. It suffices that it permutes the fibers of the restriction. -/
theorem project_equiv (e : (V → Bool) ≃ (V → Bool))
    (hm : ∀ σ, DSS.mass J 0 (e σ) = DSS.mass J 0 σ)
    (he : ∀ σ τ, (∀ v ∈ T, e σ v = e τ v) ↔ (∀ v ∈ T, σ v = τ v))
    {c : ℝ} (hF : ∀ σ, F (e σ) = c * F σ) (σ : V → Bool) :
    project J T F (e σ) = c * project J T F σ := by
  have fiber (τ : V → Bool) :
      (fun x : ↥T => e τ x.val) = (fun x : ↥T => e σ x.val) ↔
      (fun x : ↥T => τ x.val) = (fun x : ↥T => σ x.val) := by
    simpa only [funext_iff, Subtype.forall] using he τ σ
  have change (G : (V → Bool) → ℝ) (d : ℝ) (h : ∀ τ, G (e τ) = d * G τ) :
      observed J T (fun x : ↥T => e σ x.val) G =
        d * observed J T (fun x : ↥T => σ x.val) G := by
    unfold observed
    rw [← e.sum_comp, Finset.mul_sum]
    refine Finset.sum_congr rfl fun τ _ => ?_
    simp only [fiber, hm, h, mul_ite, mul_zero, mul_left_comm d]
  rw [project, project, change F c hF, change (fun _ => 1) 1 (fun _ => by simp),
    one_mul, mul_div_assoc]

/-- A global spin flip acts evenly on the projected observable whenever it
acts evenly on the original observable. -/
theorem project_even (hF : ∀ σ, F (fun v => !σ v) = F σ) (σ : V → Bool) :
    project J T F (fun v => !σ v) = project J T F σ := by
  have hm (τ : V → Bool) : DSS.mass J 0 (DSS.flipEquiv τ) = DSS.mass J 0 τ := by
    simpa only [neg_zero, DSS.flipEquiv, Equiv.coe_fn_mk] using DSS.mass_flip J 0 τ
  have he (τ υ : V → Bool) :
      (∀ v ∈ T, DSS.flipEquiv τ v = DSS.flipEquiv υ v) ↔ (∀ v ∈ T, τ v = υ v) := by
    simp [DSS.flipEquiv]
  simpa only [one_mul, DSS.flipEquiv, Equiv.coe_fn_mk] using project_equiv J T F DSS.flipEquiv hm he (c := 1)
    (fun τ => by rw [one_mul]; exact hF τ) σ

end UniqueCFT.Mixing

end
