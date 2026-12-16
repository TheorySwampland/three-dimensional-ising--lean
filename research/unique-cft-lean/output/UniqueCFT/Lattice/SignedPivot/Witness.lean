module

public import UniqueCFT.Lattice.SignedPivot.Reading
public import UniqueCFT.Lattice.Report.Collar.Local
public import UniqueCFT.Lattice.Transfer.Pairing
import Mathlib.Tactic.Linarith

/-! A finite sum of product vectors approximating a microscopic
likelihood ratio controls all pairings with unit local spin tests.
The resulting coefficients have a common bound. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.SignedPivot

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory Coupling Mixing
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
open UniqueCFT.Transfer Report.Collar Entropy.Kosaki
open QFTModel.Ising3D (SpinConfiguration)

variable {S T : Finset Site} {F G : SpinConfiguration → ℝ}
    {m : ℕ} {j : ℕ} {w : Realization ν p a μ}
    {c : Fin m → ℝ} {x y : Fin m → Lp ℝ 2 (law μ)} {δ : ℝ}

def reading (w : Realization ν p a μ) (j : ℕ) (S : Finset Site)
    (F : SpinConfiguration → ℝ) : Lp ℝ 2 (law μ) :=
  recordMap _ (measurable_record (w.measure j) S) (fun z => F (extendSpin S z))

lemma reading_mem (w : Realization ν p a μ) (j : ℕ) (S : Finset Site)
    (F : SpinConfiguration → ℝ) :
    reading w j S F ∈ spinSpace (w.measure j) S :=
  ⟨fun z => F (extendSpin S z), rfl⟩

lemma reading_ae (w : Realization ν p a μ) (j : ℕ) (h : SpinLocal S F) :
    reading w j S F =ᵐ[law μ] fun ω => F (w.spin j ω) :=
  (recordMap_ae _ (measurable_record (w.measure j) S) (fun z => F (extendSpin S z))).mono
    fun ω hω => hω.trans (h.factor (w.spin j ω))

lemma reading_norm (w : Realization ν p a μ) (j : ℕ) (h : SpinLocal S F) (hf : ∀ σ, |F σ| ≤ 1) :
    ‖reading w j S F‖ ≤ 1 := by
  have hb : ∀ᵐ ω ∂law μ, ‖reading w j S F ω‖ ≤ 1 := by
    filter_upwards [reading_ae w j h] with ω hω
    rw [hω, Real.norm_eq_abs]
    exact hf _
  simpa [measureUnivNNReal] using Lp.norm_le_of_ae_bound zero_le_one hb

lemma reading_inner (w : Realization ν p a μ) (j : ℕ) (lf : SpinLocal S F) (lg : SpinLocal T G) :
    ⟪reading w j S F, reading w j T G⟫ = ∫ σ, F σ * G σ ∂ν.val.toMeasure :=
  inner_of_sample (w.measure j) (Reads.measurable lf) (Reads.measurable lg)
    (reading_ae w j lf) (reading_ae w j lg)

def basis (c : Fin m → ℝ) (x y : Fin m → Lp ℝ 2 (law μ)) : Lp ℝ 2 (pairLaw μ) :=
  ∑ i, c i • productVector (x i) (y i)

def coefficient (c : Fin m → ℝ) (x : Fin m → Lp ℝ 2 (law μ)) (u : Lp ℝ 2 (law μ))
    (i : Fin m) : ℝ := c i * ⟪x i, u⟫

lemma coefficient_bound {u : Lp ℝ 2 (law μ)} (hu : ‖u‖ ≤ 1) (i : Fin m) :
    |coefficient c x u i| ≤ |c i| * ‖x i‖ := by
  rw [coefficient, abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm _ _).trans
    (mul_le_of_le_one_right (norm_nonneg _) hu)) (abs_nonneg _)

lemma product_norm_le {u v : Lp ℝ 2 (law μ)} (hu : ‖u‖ ≤ 1) (hv : ‖v‖ ≤ 1) :
    ‖productVector u v‖ ≤ 1 := by
  apply le_of_sq_le_sq _ zero_le_one
  rw [← real_inner_self_eq_norm_sq, productVector_inner, real_inner_self_eq_norm_sq,
    real_inner_self_eq_norm_sq, ← mul_pow]
  exact pow_le_pow_left₀ (mul_nonneg (norm_nonneg _) (norm_nonneg _))
    ((mul_le_of_le_one_right (norm_nonneg _) hv).trans hu) _

def exactVector (w : Realization ν p a μ) (j : ℕ) (S T : Finset Site) :=
  remoteVector (copies w) (fun _ => S) (fun _ => T) j

theorem paired_error (hd : dist (exactVector w j S T) (basis c x y) ≤ δ)
    (lf : SpinLocal S F) (lg : SpinLocal T G) (hf : ∀ σ, |F σ| ≤ 1) (hg : ∀ σ, |G σ| ≤ 1) :
    |(∫ σ, F σ * G σ ∂ν.val.toMeasure) -
      ∑ i, c i * (⟪x i, reading w j S F⟫ * ⟪y i, reading w j T G⟫)| ≤ δ := by
  let u := reading w j S F
  let v := reading w j T G
  have hm := product_norm_le (reading_norm w j lf hf) (reading_norm w j lg hg)
  have hh : ⟪exactVector w j S T, productVector u v⟫ = ⟪u,v⟫ :=
    spin_kernel_pair (A := fun _ => S) (B := fun _ => T) w.measure j
      (reading_mem w j S F) (reading_mem w j T G)
  let P : Lp ℝ 2 (pairLaw μ) := productVector u v
  rw [dist_eq_norm] at hd
  have h : |⟪exactVector w j S T - basis c x y, P⟫| ≤ δ :=
    (abs_real_inner_le_norm _ _).trans ((mul_le_of_le_one_right (norm_nonneg _) hm).trans hd)
  rw [inner_sub_left, show ⟪exactVector w j S T, P⟫ = ⟪u,v⟫ from hh] at h
  rw [← reading_inner w j lf lg]
  have hx : ⟪basis c x y, P⟫ = ∑ i, c i * (⟪x i,u⟫ * ⟪y i,v⟫) := by
    change ⟪∑ i, c i • productVector (x i) (y i), productVector u v⟫ = _
    simp only [sum_inner, real_inner_smul_left, productVector_inner]
  rw [hx] at h
  exact h

end UniqueCFT.SignedPivot
end
