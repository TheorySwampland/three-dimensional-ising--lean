module

public import StressTensor.Local.Grid.Scale
public import StressTensor.Local.Grid.Pairing

/-!
An exact identity between the spatial moment tensor of the noisy
observation and the normalized lattice moment, including repeated
sites.  A mask merely sets the tensor to zero on invisible tuples.
-/

@[expose] public section
noncomputable section
namespace StressTensor.Local.Grid

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open UniqueCFT.Overlap (weightedMoment)
open UniqueCFT.Entropy (readPattern)

variable (ν : CriticalState) (s L : ℕ) (m : Finset Site) {k : ℕ}

theorem observed (σ : SpinConfiguration) (x : Point 2) :
    profile ν s L m (readPattern (Affine.stencil (Box s L)) σ) x =
      if (grid s).site x ∈ Box s L ∩ m then
        coefficient ν s * spinValue σ ((grid s).site x) else 0 := by
  rw [profile,Function.comp_apply,Affine.signal_read,spatial,entry]
  by_cases h : (grid s).site x ∈ Box s L
  · by_cases hm : (grid s).site x ∈ m <;>
      simp [Affine.rawSignal,weight,h,hm,coefficient,mul_assoc]
  simp [h]

theorem tensor_eq (p : NormalizationTest) (hp : 0 < normalization ν p (mesh s))
    (x : Config 2 k) :
    tensor ν s L m x =
      if ∀ i, (grid s).site (x i) ∈ Box s L ∩ m then
        ratio ν p s ^ k * spinMomentDensity ν p (mesh s) ((grid s).site ∘ x)
      else 0 := by
  have he := Affine.integral_state ν (Box s L) (fun ω => ∏ i, profile ν s L m ω (x i))
  simp only [tensor,weightedMoment,Pi.one_apply,mul_one,← he,observed]
  split
  · next h =>
      simp only [h,ite_true,Finset.prod_mul_distrib,Finset.prod_const,Finset.card_univ,
        Fintype.card_fin,integral_const_mul,ratio,mul_pow,spinMomentDensity,Function.comp_apply]
      rw [mul_assoc,mul_div_cancel₀ _ (pow_ne_zero k hp.ne')]
  · next h =>
      obtain ⟨i,hi⟩ := not_forall.mp h
      have hz (σ : SpinConfiguration) :
          (∏ j, if (grid s).site (x j) ∈ Box s L ∩ m then
            coefficient ν s * spinValue σ ((grid s).site (x j)) else 0) = 0 :=
        Finset.prod_eq_zero (Finset.mem_univ i) (ite_eq_right hi)
      simp only [hz,integral_zero]

theorem tensor_bound (p : NormalizationTest) (hp : 0 < normalization ν p (mesh s))
    (x : Config 2 k) :
    |tensor ν s L m x| ≤ |ratio ν p s ^ k| *
      |spinMomentDensity ν p (mesh s) ((grid s).site ∘ x)| := by
  rw [tensor_eq ν s L m p hp]
  split
  · exact (abs_mul _ _).le
  rw [abs_zero]
  exact mul_nonneg (abs_nonneg _) (abs_nonneg _)

end StressTensor.Local.Grid
