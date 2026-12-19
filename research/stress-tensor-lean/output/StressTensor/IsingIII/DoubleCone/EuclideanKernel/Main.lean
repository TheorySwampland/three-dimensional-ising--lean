module

public import StressTensor.IsingIII.DoubleCone.EuclideanKernel.Frame
public import StressTensor.IsingIII.DoubleCone.EuclideanKernel.Weight
public import StressTensor.IsingIII.DoubleCone.Euclidean.Inverse
public import QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.Definition
import StressTensor.Primary.Motion
import StressTensor.Spin.Main

/-! Euclidean covariance of the mixed kernel in the double-cone chart.
The purely magnetic law is also available without any stress realization. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone

open Matrix QFTInfra.Foundation
open QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor

open UniqueCFT.Kelvin (inv)
open QFTModel.Ising3D
open QFTInfra.WightmanAxiom (WightmanFamily)

variable {k m : ℕ} {x : Config 2 k} {y : Config 2 m} {Δ : ℝ}
    {K : MixedKernel} {J : CorrelationKernel}

private theorem h_config (hx : ∀ i, x i ≠ ex) :
    h ∘ x = fun i => (2 : ℝ) • rhoMatrix.mulVec (inv (x i - ex)) + (-ex) := by
  funext i
  rw [Function.comp_apply, h_kelvin (hx i), rhoMatrix_mulVec, sub_eq_add_neg]

theorem euclidean_separated (hs : IsSeparated x y)
    (hx : ∀ i, x i ≠ ex) (hy : ∀ j, y j ≠ ex) : IsSeparated (h ∘ x) (h ∘ y) := by
  obtain ⟨h₁, h₂, h₃⟩ := separated_iff.mp hs
  exact separated_iff.mpr
    ⟨fun i j e => h₁ (h_injOn (hx i) (hx j) e),
      fun i j e => h₂ (h_injOn (hy i) (hy j) e),
      fun i j e => h₃ i j (h_injOn (hx i) (hy j) e)⟩

/-- Transport every stress polarization by the local orthogonal frame.
The factors are placed on the image kernel, with dimensions three and Δ. -/
theorem euclidean_kernel (hp : IsPrimary Δ K) (hs : IsSeparated x y)
    (hx : ∀ i, x i ≠ ex) (hy : ∀ j, y j ≠ ex) (A : Fin k → Tensor) :
    K k m x y A = (∏ i, euclideanScale (x i) ^ 3) * (∏ j, euclideanScale (y j) ^ Δ) *
      K k m (h ∘ x) (h ∘ y) (fun i => transform (euclideanFrame (x i)) (A i)) := by
  let u := fun z : Point 2 => z - ex
  have hs' := Primary.separated_map hs (g := u) (fun _ _ e => sub_left_inj.mp e)
  have hs'' := Primary.separated_map hs' UniqueCFT.Kelvin.inv_bijective.1
  have ht : K k m (u ∘ x) (u ∘ y) A = K k m x y A := by
    have hsimi : Primary.Similar Δ K k := fun {_} _ _ hs₀ B => (hp k _ _ _ hs₀ B).1
    simpa only [u, Function.comp_def, sub_eq_add_neg] using hsimi.translate hs A (-ex)
  have hi : K k m (inv ∘ u ∘ x) (inv ∘ u ∘ y)
      (fun i => transform (inversionMatrix (u (x i))) (A i)) =
      ((∏ i, radius (u (x i)) ^ 6) * (∏ j, radius (u (y j)) ^ (2 * Δ))) *
        K k m (u ∘ x) (u ∘ y) A :=
    (hp k m _ _ hs' A).2 (fun i => sub_ne_zero.mpr (hx i)) (fun j => sub_ne_zero.mpr (hy j))
  have hm := (hp k m _ _ hs'' (fun i => transform (inversionMatrix (u (x i))) (A i))).1
    rhoMatrix (-ex) 2 rhoMatrix_orthogonal zero_lt_two
  rw [hi, ht, ← mul_assoc] at hm
  dsimp only [Function.comp_apply, u] at hm
  rw [h_config hx, h_config hy]
  simp only [euclideanFrame_transform]
  rw [hm, ← mul_assoc, euclidean_weight_cancel Δ hx hy, one_mul]

/-- Magnetic covariance uses only the given magnetic conformal law.
In particular no stress insertion is needed to move the magnetic vectors. -/
theorem euclidean_magnetic_of_covariant (hJ : IsConformallyCovariant Δ J)
    (hs : Function.Injective y) (hy : ∀ j, y j ≠ ex) :
    J m y = (∏ j, euclideanScale (y j) ^ Δ) * J m (h ∘ y) := by
  let u : Config 2 m := fun j => y j - ex
  have hu : Function.Injective u := fun _ _ e => hs (sub_left_inj.mp e)
  have ht : J m u = J m y := by
    simpa only [u, sub_eq_add_neg, one_mulVec, one_smul, Real.one_rpow, one_mul] using
      (hJ m y hs).1 1 (-ex) 1 (by simp) one_pos
  have hi : J m (inv ∘ u) = (∏ j, radius (u j) ^ (2 * Δ)) * J m u :=
    (hJ m u hu).2 fun j => sub_ne_zero.mpr (hy j)
  have hm := (hJ m _ (UniqueCFT.Kelvin.inv_bijective.1.comp hu)).1 rhoMatrix (-ex) 2
    rhoMatrix_orthogonal zero_lt_two
  rw [hi, ht, ← mul_assoc] at hm
  dsimp only [Function.comp_apply, u] at hm
  have hc := euclidean_weight_cancel Δ (x := (Fin.elim0 : Config 2 0)) (fun i => i.elim0) hy
  simp only [Fin.prod_univ_zero, one_mul, Nat.cast_zero, mul_zero, zero_add, ← neg_mul] at hc
  rw [h_config hy, hm, ← mul_assoc, hc, one_mul]

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {ℓ : ℝ × ℝ} {T : StressInsertion} {C : ℝ} {u : Point 2}

/-- The magnetic restriction of this realization is the prescribed kernel
at every separated tuple, without a normalization change. -/
theorem euclidean_magnetic_eq (hσ : IsMagneticCFTLimit ν z μ R Δ)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (hJ : RepresentsSeparatedMoments μ J)
    (hs : Function.Injective y) : magneticKernel T.kernel m y = J m y :=
  magnetic_kernel_eq hσ hJ hT.separatedLimit hs

/-- The zero-stress restriction gives the identical transport formula
for every representative of the specified magnetic moments. -/
theorem euclidean_magnetic (hσ : IsMagneticCFTLimit ν z μ R Δ)
    (hT : IsStressEnergyTensor ν z μ Δ ℓ T C) (hJ : RepresentsSeparatedMoments μ J)
    (hs : Function.Injective y) (hy : ∀ j, y j ≠ ex) :
    J m y = (∏ j, euclideanScale (y j) ^ Δ) * J m (h ∘ y) := by
  have hs' : Function.Injective (h ∘ y) :=
    fun i j e => hs (h_injOn (hy i) (hy j) e)
  rw [← euclidean_magnetic_eq hσ hT hJ hs, ← euclidean_magnetic_eq hσ hT hJ hs']
  have h₀ : IsSeparated (Fin.elim0 : Config 2 0) y :=
    separated_iff.mpr ⟨Function.injective_of_subsingleton _, hs, fun i _ => i.elim0⟩
  have he := euclidean_kernel hT.primary h₀ (fun i => i.elim0) hy Fin.elim0
  rw [show h ∘ (Fin.elim0 : Config 2 0) = Fin.elim0 from Subsingleton.elim _ _,
    show (fun i : Fin 0 => transform (euclideanFrame (Fin.elim0 i)) (Fin.elim0 i)) =
      Fin.elim0 from Subsingleton.elim _ _] at he
  simpa only [magneticKernel, Fin.prod_univ_zero, one_mul] using he

/-- A single stress and an arbitrary magnetic background, for the same
realization that supplies the zero-stress kernel. -/
theorem euclidean_one_stress (hT : IsStressEnergyTensor ν z μ Δ ℓ T C)
    (hs : IsSeparated ![u] y) (hu : u ≠ ex) (hy : ∀ j, y j ≠ ex) (A : Tensor) :
    T.kernel 1 m ![u] y ![A] = euclideanScale u ^ 3 * (∏ j, euclideanScale (y j) ^ Δ) *
      T.kernel 1 m ![h u] (h ∘ y) ![transform (euclideanFrame u) A] := by
  have he := euclidean_kernel hT.primary hs (fun i => by fin_cases i; exact hu) hy ![A]
  rw [show h ∘ ![u] = ![h u] from by funext i; fin_cases i; rfl,
    show (fun i : Fin 1 => transform (euclideanFrame (![u] i)) (![A] i)) =
      ![transform (euclideanFrame u) A] from by funext i; fin_cases i; rfl] at he
  simpa only [Fin.prod_univ_one, Matrix.cons_val_zero] using he

end StressTensor.IsingIII.DoubleCone
end
