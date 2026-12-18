module

public import StressTensor.Conservation.Basic
public import StressTensor.Conservation.Isolate

/-! Translate an entire separated configuration without changing the
divergence in its first slot. Differentiation only uses points in the
open separated region. -/

@[expose] public section
noncomputable section
namespace StressTensor.Conservation

open Filter QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology

variable {K : MixedKernel} {Δ : ℝ} {k m : ℕ} {x : Point 2} {p : Config 2 k} {q : Config 2 m}

/-- Restrict the smooth mixed kernel to a single variable, with the
other insertions and all polarization matrices held fixed. -/
theorem head_diff (hs : IsSmoothOffDiagonal K) (h : IsSeparated (Fin.cons x p) q)
    (A : Fin k → Tensor) (B : Tensor) :
    DifferentiableAt ℝ (fun u : Point 2 => K (k+1) m (Fin.cons u p) q (Fin.cons B A)) x := by
  have hcons : DifferentiableAt ℝ (fun u : Point 2 => (Fin.cons u p : Config 2 (k+1))) x := by
    refine differentiableAt_pi.mpr fun i => ?_
    cases i using Fin.cases with
    | zero => simp only [Fin.cons_zero]; exact differentiableAt_id
    | succ d => simp only [Fin.cons_succ]; exact differentiableAt_const _
  have hpair : DifferentiableAt ℝ (fun u : Point 2 => ((Fin.cons u p : Config 2 (k+1)), q)) x :=
    hcons.prodMk (differentiableAt_const _)
  have hd := (hs (k+1) m (Fin.cons B A)).differentiableOn (by simp) (Fin.cons x p, q) h
  exact (hd.comp x (hpair.differentiableWithinAt (s := {u | IsSeparated (Fin.cons u p) q}))
    (fun _ hu => hu)).differentiableAt (head_eventually h)

/-- The translation subgroup has unit conformal factor and acts trivially
on every polarization. -/
theorem head_value_translate (hp : IsPrimary Δ K) (h : IsSeparated (Fin.cons x p) q)
    (a : Point 2) (A : Fin k → Tensor) (B : Tensor) :
    K (k+1) m (Fin.cons (x+a) (fun i => p i + a)) (fun j => q j + a) (Fin.cons B A) =
      K (k+1) m (Fin.cons x p) q (Fin.cons B A) := by
  have he := (hp (k+1) m _ _ h (Fin.cons B A)).1 1 a 1 (by simp) one_pos
  have hc : (fun i => (Fin.cons x p : Config 2 (k+1)) i + a) = Fin.cons (x + a) (fun i => p i + a) := by
    funext i
    cases i using Fin.cases <;> simp
  simpa only [Matrix.one_mulVec, one_smul, transform, Matrix.transpose_one, Matrix.one_mul,
    Matrix.mul_one, Real.one_rpow, one_mul, hc] using he

theorem head_fderiv_translate (hp : IsPrimary Δ K) (hs : IsSmoothOffDiagonal K)
    (h : IsSeparated (Fin.cons x p) q) (a : Point 2) (A : Fin k → Tensor) (B : Tensor) :
    fderiv ℝ (fun u : Point 2 => K (k+1) m (Fin.cons u (fun i => p i + a))
      (fun j => q j + a) (Fin.cons B A)) (x+a) =
      fderiv ℝ (fun u : Point 2 => K (k+1) m (Fin.cons u p) q (Fin.cons B A)) x := by
  let F (u : Point 2) := K (k+1) m (Fin.cons u (fun i => p i + a))
    (fun j => q j + a) (Fin.cons B A)
  have hd := (hasFDerivAt_comp_add_right (𝕜 := ℝ) (f := F) (x := x) a).mpr
    (head_diff hs (head_translate h a) A B).hasFDerivAt
  refine (hd.congr_of_eventuallyEq ?_).fderiv.symm
  filter_upwards [head_eventually h] with u hu
  exact (head_value_translate hp hu a A B).symm

theorem head_div_translate (hp : IsPrimary Δ K) (hs : IsSmoothOffDiagonal K)
    (h : IsSeparated (Fin.cons x p) q) (a : Point 2) (A : Fin k → Tensor) (b : Fin 3) :
    headDivergence K (x + a) (fun i => p i + a) (fun j => q j + a) A b =
      headDivergence K x p q A b := by
  unfold headDivergence
  refine Finset.sum_congr rfl fun d _ => ?_
  rw [head_fderiv_translate hp hs h a A]

open UniqueCFT

/-- Transfer the plane inequality to an arbitrary distinguished point.
The inversion argument need only deal with configurations avoiding zero. -/
theorem head_conserved_of_inversion (hp : IsPrimary Δ K) (hs : IsSmoothOffDiagonal K)
    (h : IsPlaneConserved K)
    (hinv : ∀ {k m : ℕ} {x : Point 2} {p : Config 2 k} {q : Config 2 m},
      IsSeparated (Fin.cons x p) q → x ≠ 0 → (∀ i, p i ≠ 0) → (∀ j, q j ≠ 0) →
      (∀ (A : Fin k → Tensor) (b : Fin 3), headDivergence K (Kelvin.inv x)
        (fun i => Kelvin.inv (p i)) (fun j => Kelvin.inv (q j)) A b = 0) →
      ∀ (A : Fin k → Tensor) (b : Fin 3), headDivergence K x p q A b = 0) :
    IsHeadConserved K := by
  intro k m x p q hsep A b
  obtain ⟨a, v, hx, hp', hq', hneg, hpos, hpos'⟩ := isolate hsep
  rw [← head_div_translate hp hs hsep a A b]
  refine hinv (head_translate hsep a) hx hp' hq' ?_ A b
  intro B c
  have hi := head_invert (head_translate hsep a)
  rw [← head_div_translate hp hs hi v B c]
  exact h k m _ _ _ (head_translate hi v) hneg hpos hpos' B c

end StressTensor.Conservation
end
