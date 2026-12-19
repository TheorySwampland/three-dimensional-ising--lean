module

public import StressTensor.IsingIII.Score.Sparse.SymmetryLocal
import StressTensor.Reflection.Translate
import Mathlib.Tactic.Ring

/-! Full signed permutation covariance of the weighted lattice tensor.
At the origin the face average is a mixed centered difference, so reflecting
one of its axes contributes one sign. Translation then treats any anchor. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score.Sparse

open QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Report.Spatial (Cube)

private theorem face_signed (σ : SpinConfiguration) (g : Cube) (i j : Fin 3) :
    faceAverage (σ ∘ g.site) 0 (g.axis i) (g.axis j) =
      (if g.reverse i then (-1 : ℝ) else 1) * (if g.reverse j then (-1 : ℝ) else 1) *
        faceAverage σ 0 i j := by
  have hu (k : Fin 3) : g.site (Pi.single (g.axis k) 1) =
      Cube.sign (g.reverse k) (Pi.single k 1 : Site) := by
    change g.act _ = _
    rw [Cube.unit_axis, Equiv.symm_apply_apply]
  have ha (x y : Site) : g.site (x + y) = g.site x + g.site y := g.act_add x y
  have hs (x y : Site) : g.site (x - y) = g.site x - g.site y := g.act_sub x y
  have hn (x : Site) : g.site (-x) = -g.site x := by
    simpa only [zero_sub, Contact.site_zero] using hs 0 x
  have he (x : Site) : spinValue (σ ∘ g.site) x = spinValue σ (g.site x) := rfl
  simp only [Contact.face_center, he, ha, hs, hn, Contact.site_zero, hu]
  cases g.reverse i <;> cases g.reverse j <;>
    simp only [Cube.sign, Bool.false_eq_true, ite_false, ite_true, neg_neg, sub_eq_add_neg] <;>
    ring

private theorem tensor_signed_origin (ℓ : ℝ × ℝ) (σ : SpinConfiguration) (g : Cube)
    (i j : Fin 3) :
    latticeTensor ℓ (σ ∘ g.site) 0 (g.axis i) (g.axis j) =
      (if g.reverse i then (-1 : ℝ) else 1) * (if g.reverse j then (-1 : ℝ) else 1) *
        latticeTensor ℓ σ 0 i j := by
  by_cases hij : i = j
  · subst j
    simp only [latticeTensor, Matrix.of_apply, ite_true, Contact.site_bond, Equiv.symm_apply_apply]
    rw [Equiv.sum_comp g.axis.symm (bond σ 0)]
    split <;> ring
  simp only [latticeTensor, Matrix.of_apply, ite_eq_right hij,
    ite_eq_right (g.axis.injective.ne hij), face_signed]
  ring

/-- The original radius-one tensor transforms as a rank-two tensor under
all permutations and all independent coordinate reversals. -/
theorem latticeTensor_cubic (ℓ : ℝ × ℝ) (σ : SpinConfiguration) (x : Site)
    (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → Bool) (i j : Fin 3) :
    latticeTensor ℓ (σ ∘ signedSite π ε) x (π i) (π j) =
      (if ε i then (-1 : ℝ) else 1) * (if ε j then (-1 : ℝ) else 1) *
        latticeTensor ℓ σ (signedSite π ε x) i j := by
  let g : Cube := ⟨π, ε⟩
  have ht (τ : SpinConfiguration) (y : Site) :
      latticeTensor ℓ (fun u => τ (u + y)) 0 = latticeTensor ℓ τ y := by
    rw [← tensor_translate, zero_add]
  have he : (fun u => (σ ∘ signedSite π ε) (u + x)) =
      (fun w => σ (w + g.site x)) ∘ g.site := by
    funext u
    exact congrArg σ (g.act_add u x)
  rw [← ht _ x, he, ← ht σ (signedSite π ε x)]
  exact tensor_signed_origin ℓ (fun w => σ (w + g.site x)) g i j

variable {r : ℝ → ℕ} {W : Weight}

/-- The signed scalar action on the weight leaves exactly the two
coordinate signs of the selected tensor entry. -/
theorem IsLocalWeight.template_cubic (h : IsLocalWeight r W) (ℓ : ℝ × ℝ) (a : ℝ)
    (σ : SpinConfiguration) (x : Site) (π : Equiv.Perm (Fin 3)) (ε : Fin 3 → Bool)
    (i j : Fin 3) :
    template ℓ W a (σ ∘ signedSite π ε) x (π i) (π j) =
      (if ε i then (-1 : ℝ) else 1) * (if ε j then (-1 : ℝ) else 1) *
        template ℓ W a σ (signedSite π ε x) i j := by
  simp only [template, Matrix.smul_apply, smul_eq_mul, h.cubic, latticeTensor_cubic]
  ring

theorem IsLocalWeight.template_inversion (h : IsLocalWeight r W) (ℓ : ℝ × ℝ) (a : ℝ)
    (σ : SpinConfiguration) (x : Site) :
    template ℓ W a (fun y => σ (-y)) x = template ℓ W a σ (-x) := by
  ext i j
  have he := h.template_cubic ℓ a σ x (Equiv.refl _) (fun _ => true) i j
  change template ℓ W a (fun y => σ (-y)) x i j =
    (-1 : ℝ) * (-1) * template ℓ W a σ (-x) i j at he
  simpa only [neg_mul_neg, one_mul] using he

end StressTensor.IsingIII.Score.Sparse
end
