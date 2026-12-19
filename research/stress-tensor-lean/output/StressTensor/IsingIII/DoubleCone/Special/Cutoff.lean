module

public import StressTensor.IsingIII.DoubleCone.Special.Push
public import StressTensor.IsingIII.Deformation.Variation.Weight
import StressTensor.Ward.Test
import Mathlib.Analysis.Calculus.BumpFunction.Normed

/-! A compact vector field can agree with a special conformal generator
near a point. On that open set its divergence is three times the magnetic weight. -/

@[expose] public section
noncomputable section
namespace StressTensor.IsingIII.DoubleCone.Special

open Filter Set QFTInfra.Foundation
open QFTInfra.WightmanAxiom (WightmanFamily)
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor.RealTime
open UniqueCFT UniqueCFT.GNS.Spectrum
open FieldIdentity (LocalWord)
open scoped Topology ContDiff InnerProductSpace SchwartzMap

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {μ : FieldLaw}
    {R : WightmanFamily 2} {Δ : ℝ} {n m : ℕ} {a r : ℝ} {i : Fin 3}
    {O P : Set (Point 2)} {x y : Point 2} {f : RealTest}
    {F : Fin n → RealTest} {G : Fin m → RealTest}

open Deformation.Variation (Motion)
variable {v : Fin 3 → RealTest} {s t δ : ℝ}

def agreement (i : Fin 3) (v : Fin 3 → RealTest) : Set (Point 2) :=
  interior {x | ∀ j, v j x = field i 0 x j}

theorem cutoff (i : Fin 3) (p : Point 2) :
    ∃ v : Fin 3 → RealTest, IsCompactFamily v ∧ p ∈ agreement i v := by
  let b : ContDiffBump p := ⟨1,2,one_pos,one_lt_two⟩
  let u (j : Fin 3) (x : Point 2) := b x * field i 0 x j
  have hc (j : Fin 3) : HasCompactSupport (u j) := b.hasCompactSupport.mul_right
  have hs (j : Fin 3) : ContDiff ℝ ∞ (u j) :=
    b.contDiff.mul (contDiff_pi.mp (field_smooth i 0) j)
  refine ⟨fun j => (hc j).toSchwartzMap (hs j), fun j => hc j, mem_interior_iff_mem_nhds.mpr ?_⟩
  filter_upwards [b.eventuallyEq_one] with x (hx : b x = 1) j
  change b x * field i 0 x j = _
  rw [hx, one_mul]

theorem diagonal_line (i j : Fin 3) (x : Point 2) (t : ℝ) :
    field i 0 (x + t • basis j) j = field i 0 x j + t * density i 0 x +
      t ^ 2 * field i 0 (basis j) j := by
  simp only [field, density, zero_smul, sub_zero, Ward.special, Pi.add_apply, Pi.smul_apply,
    Pi.sub_apply, smul_eq_mul]
  fin_cases i <;> fin_cases j <;> norm_num [basis, Ward.pairing, Pi.single_apply] <;> ring

theorem diagonal_deriv (i j : Fin 3) (x : Point 2) :
    HasDerivAt (fun t : ℝ => field i 0 (x + t • basis j) j) (density i 0 x) 0 := by
  simp_rw [diagonal_line]
  simpa using ((((hasDerivAt_id' (0 : ℝ)).mul_const (density i 0 x)).const_add
    (field i 0 x j)).fun_add (((hasDerivAt_id' (0 : ℝ)).fun_pow 2).mul_const
      (field i 0 (basis j) j)))

theorem partial_at (hx : x ∈ agreement i v) (j : Fin 3) :
    partialTest j (v j) x = density i 0 x := by
  have he : ∀ᶠ y in 𝓝 x, ∀ k, v k y = field i 0 y k := mem_interior_iff_mem_nhds.mp hx
  have hl : Tendsto (fun t : ℝ => x + t • basis j) (𝓝 0) (𝓝 x) :=
    by simpa only [zero_smul, add_zero] using (line x (basis j)).continuousAt.tendsto
  rw [StressTensor.Ward.partial_apply]
  exact (through_test (line x (basis j)) (x := x) (by simp) (v j)).unique
    ((diagonal_deriv i j x).congr_of_eventuallyEq ((hl.eventually he).mono fun _ h => h j))

theorem divergence_at (hx : x ∈ agreement i v) :
    divergence v x = 3 * density i 0 x := by
  simp only [divergence, sum_apply, partial_at hx, Finset.sum_const, Finset.card_univ,
    Fintype.card_fin, nsmul_eq_mul, Nat.cast_ofNat]

theorem cutoff_tangent (Δ : ℝ) (hf : Window.Local (agreement i v) f) :
    wardTest Δ v f = tangent Δ i 0 f hf.1 := by
  apply SchwartzMap.ext
  intro x
  rw [Motion.ward_formula, tangent_apply, map_neg]
  by_cases hx : x ∈ tsupport ⇑f
  · have he : Strain.velocity v x = field i 0 x := funext (interior_subset (hf.2 hx))
    rw [variation, he, divergence_at (hf.2 hx)]
    ring
  rw [image_eq_zero_of_notMem_tsupport hx, fderiv_zero hx, variation_zero Δ i 0 hx,
    mul_zero, zero_apply, neg_zero, add_zero]

#check @cutoff
#print axioms cutoff
#check @diagonal_line
#print axioms diagonal_line
#check @diagonal_deriv
#print axioms diagonal_deriv
#check @partial_at
#print axioms partial_at
#check @divergence_at
#print axioms divergence_at
#check @cutoff_tangent
#print axioms cutoff_tangent

end StressTensor.IsingIII.DoubleCone.Special
end
