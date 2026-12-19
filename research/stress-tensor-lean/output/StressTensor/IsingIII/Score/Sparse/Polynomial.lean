module

public import StressTensor.IsingIII.Score.Sparse.Product
public import StressTensor.Reflection.Translate
import Mathlib.Tactic.Ring

/-! Erasing the weights in the presence of the original one-ring
tensors and an arbitrary magnetic polynomial. Repeated magnetic sites
and contacts with stress sites are allowed. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.Score.Sparse

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open scoped Topology
open StressTensor.IsingIII.Fluctuation
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (mem_translate)

variable {m n t k : ℕ} {p : Fin t → Site} {S : Fin t → ℕ → Finset Site}

theorem tensor_fixed (ℓ : ℝ × ℝ) {x o : Site} (h : ¬close o x) (σ : SpinConfiguration) :
    latticeTensor ℓ (toggle {x} σ) o = latticeTensor ℓ σ o := by
  ext i j
  apply tensor_local ℓ o i j (toggle {x} σ) σ
  intro y hy
  have hne : y ≠ x := by
    rintro rfl
    apply h
    intro d
    have hb : y - o ∈ box 1 := mem_translate.mp hy
    exact abs_le.mpr (Finset.mem_Icc.mp (Fintype.mem_piFinset.mp hb d))
  simp [toggle, hne]

private theorem all_remote (h : ∀ i, Layout k (p i) (S i))
    (hs : Apart (4 * (k * n + 1)) p) {i : Fin t} {j : ℕ} (hj : j < n)
    {x : Site} (hx : x ∈ S i j) (l : Fin t) : ¬close (p l) x := by
  by_cases hil : i = l
  · subst l
    exact (h i).away j x hx
  intro hc
  apply apart_disjoint hs hil ((h i).bound n j hj x hx x (close_self x))
  apply Fintype.mem_piFinset.mpr
  intro d
  apply Finset.mem_Icc.mpr
  change _ ≤ x d - p l d ∧ x d - p l d ≤ _
  have := abs_le.mp (hc d)
  omega

/-- The unused spin can be chosen after the labeled magnetic sites are
known. The number of stress factors does not enter the degree bound. -/
theorem erase_monomial (ν : CriticalState) (ℓ : ℝ × ℝ)
    (h : ∀ i, Layout k (p i) (S i)) (hs : Apart (4 * (k * n + 1)) p)
    (hm : m < 6 * k) (A : Fin t → Tensor) (q : Fin m → Site) :
    (∫ σ, (∏ i, weightOf (S i) n σ * contract (A i) (latticeTensor ℓ σ (p i))) *
      (∏ j, spinValue σ (q j)) ∂ν.val.toMeasure) =
      ∫ σ, (∏ i, contract (A i) (latticeTensor ℓ σ (p i))) *
        (∏ j, spinValue σ (q j)) ∂ν.val.toMeasure := by
  let F (σ : SpinConfiguration) :=
    (∏ i, contract (A i) (latticeTensor ℓ σ (p i))) * ∏ j, spinValue σ (q j)
  have hc : Continuous F := (continuous_finsetProd _ (fun i _ =>
    continuous_contract ℓ (p i) (A i))).mul (continuous_finsetProd _ (fun j _ =>
      continuous_spin (q j)))
  have hu (i : Fin t) (j : ℕ) (hj : j < n) :
      ∃ x ∈ S i j, ∀ σ, F (toggle {x} σ) = F σ := by
    obtain ⟨x, hx, he⟩ := (h i).unused hm q j
    refine ⟨x, hx, fun σ => ?_⟩
    have ht (l : Fin t) := tensor_fixed ℓ (all_remote h hs hj hx l) σ
    have hq (l : Fin m) : spinValue (toggle {x} σ) (q l) = spinValue σ (q l) := by
      simp only [spinValue_toggle, Finset.mem_singleton, ite_eq_right (he l)]
    simp only [F, ht, hq]
  simpa only [Finset.prod_mul_distrib, mul_assoc, F] using erase_many ν h hs F hc hu

/-- Continuity and linearity on the submodule of finite spin polynomials. -/
theorem polynomial_extension (ν : CriticalState) {U V : SpinConfiguration → ℝ}
    (hU : Continuous U) (hV : Continuous V)
    (he : ∀ d ≤ m, ∀ q : Fin d → Site,
      (∫ σ, U σ * (∏ j, spinValue σ (q j)) ∂ν.val.toMeasure) =
        ∫ σ, V σ * (∏ j, spinValue σ (q j)) ∂ν.val.toMeasure)
    {P : SpinConfiguration → ℝ} (hP : P ∈ spinPolynomials m) :
    Continuous P ∧ (∫ σ, U σ * P σ ∂ν.val.toMeasure) = ∫ σ, V σ * P σ ∂ν.val.toMeasure := by
  have hi {X Y : SpinConfiguration → ℝ} (hx : Continuous X) (hy : Continuous Y) :
      Integrable (fun σ => X σ * Y σ) ν.val.toMeasure :=
    (hx.mul hy).integrable_of_hasCompactSupport (.of_compactSpace _)
  unfold spinPolynomials at hP
  induction hP using Submodule.span_induction with
  | mem P hp =>
    obtain ⟨d, hd, q, rfl⟩ := hp
    exact ⟨continuous_finsetProd _ (fun j _ => continuous_spin (q j)), he d hd q⟩
  | zero => exact ⟨continuous_const, by simp⟩
  | add P Q _ _ hp hq =>
    refine ⟨hp.1.add hq.1, ?_⟩
    simp only [Pi.add_apply, mul_add]
    rw [integral_add (hi hU hp.1) (hi hU hq.1), integral_add (hi hV hp.1) (hi hV hq.1),
      hp.2, hq.2]
  | smul b P _ hp =>
    refine ⟨continuous_const.smul hp.1, ?_⟩
    simp only [Pi.smul_apply, smul_eq_mul, mul_left_comm _ b, integral_const_mul, hp.2]

theorem erase_polynomial (ν : CriticalState) (ℓ : ℝ × ℝ)
    (h : ∀ i, Layout k (p i) (S i)) (hs : Apart (4 * (k * n + 1)) p)
    (hm : m < 6 * k) (A : Fin t → Tensor) {P : SpinConfiguration → ℝ}
    (hP : P ∈ spinPolynomials m) :
    (∫ σ, (∏ i, weightOf (S i) n σ * contract (A i) (latticeTensor ℓ σ (p i))) *
      P σ ∂ν.val.toMeasure) =
      ∫ σ, (∏ i, contract (A i) (latticeTensor ℓ σ (p i))) * P σ ∂ν.val.toMeasure :=
  (polynomial_extension ν
    (continuous_finsetProd _ (fun i _ =>
      (continuous_weightOf (S i) n).mul (continuous_contract ℓ (p i) (A i))))
    (continuous_finsetProd _ (fun i _ => continuous_contract ℓ (p i) (A i)))
    (fun _ hd q => erase_monomial ν ℓ h hs (hd.trans_lt hm) A q) hP).2

end StressTensor.IsingIII.Score.Sparse
end
