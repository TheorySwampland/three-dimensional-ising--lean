module

public import StressTensor.Reflection.Translate
public import StressTensor.Unit.Scale
public import UniqueCFT.Lattice.Signed.Prediction
import NonzeroQFT.AtlasUpperCubeGeometry

/-! Exact replacement by a complete one-layer shell at each center.
The predictors need not be independent. At each replacement, the other
unreplaced stencils and the shells already used lie outside the current
open cube. An additional local exterior reading is allowed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Joint

open MeasureTheory QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing UniqueCFT.Transfer
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius latticeRadius_eq_zero mem_box_iff_latticeRadius_le)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate mem_translate)
open IsingI.Harnack (radius_triangle radius_symm)

variable {ι : Type*} {A : Finset Site} {F G : SpinConfiguration → ℝ}
    {p : Site} {R : ℕ}

def stencil (p : Site) : Finset Site := translate p (box 1)

theorem mem_stencil {y : Site} : y ∈ stencil p ↔ latticeRadius (y - p) ≤ 1 := by
  rw [stencil, mem_translate]
  exact mem_box_iff_latticeRadius_le

/-- Prediction of an arbitrary one-ring reading, in its own field units. -/
def forecast (ν : CriticalState) (R : ℕ) (p : Site) (F : SpinConfiguration → ℝ) :=
  recordPrediction ν.val (stencil p) (shell p R) F

theorem forecast_local (ν : CriticalState) (R : ℕ) (p : Site) (F : SpinConfiguration → ℝ) :
    SpinLocal (shell p R) (forecast ν R p F) :=
  recordPrediction_local _ _ _ _

theorem replace_one (ν : CriticalState) (hR : 1 < R) (hf : SpinLocal (stencil p) F)
    (hg : SpinLocal A G) (ha : ∀ y ∈ A, R ≤ latticeRadius (y - p)) :
    (∫ σ, forecast ν R p F σ * G σ ∂ν.val.toMeasure) =
      ∫ σ, F σ * G σ ∂ν.val.toMeasure :=
  recordPrediction_separated ν (separates_shell ν
    (fun _ hy => (mem_stencil.mp hy).trans_lt hR) ha) hf hg

theorem local_product (s : Finset ι) {B : ι → Finset Site} {f : ι → SpinConfiguration → ℝ}
    (hf : ∀ i, SpinLocal (B i) (f i)) :
    SpinLocal (s.biUnion B) (fun σ => ∏ i ∈ s, f i σ) :=
  fun σ τ h => Finset.prod_congr rfl fun i hi =>
    hf i σ τ fun q hq => h q (Finset.mem_biUnion.mpr ⟨i, hi, hq⟩)

/-- Exterior pairing of a product of one-ring observables against any
finite exterior datum. There is no restriction on the number of slots. -/
theorem replace_product (ν : CriticalState) (hR : 1 < R)
    (s : Finset ι) (p : ι → Site) (f : ι → SpinConfiguration → ℝ)
    (hf : ∀ i, SpinLocal (stencil (p i)) (f i))
    (hg : SpinLocal A G) (ha : ∀ i ∈ s, ∀ y ∈ A, R ≤ latticeRadius (y - p i))
    (hp : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → 2 * R ≤ latticeRadius (p i - p j)) :
    (∫ σ, G σ * (∏ i ∈ s, f i σ) ∂ν.val.toMeasure) =
      ∫ σ, G σ * (∏ i ∈ s, forecast ν R (p i) (f i) σ) ∂ν.val.toMeasure := by
  classical
  induction s using Finset.induction_on generalizing A G with
  | empty => simp
  | @insert i s hi ih =>
    have far (j : ι) (hj : j ∈ s) : 2 * R ≤ latticeRadius (p i - p j) :=
      hp i (Finset.mem_insert_self _ _) j (Finset.mem_insert_of_mem hj)
        (by rintro rfl; exact hi hj)
    have ho : ∀ y ∈ A ∪ s.biUnion (fun j => stencil (p j)), R ≤ latticeRadius (y - p i) := by
      intro y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · exact ha i (Finset.mem_insert_self _ _) y hy
      obtain ⟨j, hj, hy⟩ := Finset.mem_biUnion.mp hy
      have ht := radius_triangle (p i) y (p j)
      rw [radius_symm (p i) y] at ht
      have := far j hj
      have := mem_stencil.mp hy
      omega
    have he := replace_one ν hR (hf i) (hg.product (local_product s hf)) ho
    have hh := ih (hg.product (forecast_local ν R (p i) (f i))) (by
      intro j hj y hy
      rcases Finset.mem_union.mp hy with hy | hy
      · exact ha j (Finset.mem_insert_of_mem hj) y hy
      have ht := radius_triangle (p i) y (p j)
      rw [radius_symm (p i) y, mem_shell.mp hy] at ht
      have := far j hj
      omega) (fun j hj k hk => hp j (Finset.mem_insert_of_mem hj) k (Finset.mem_insert_of_mem hk))
    simp only [Finset.prod_insert hi]
    simp only [mul_assoc] at hh
    simp only [mul_left_comm (f i _), mul_left_comm (forecast ν R (p i) _ _)] at he
    exact he.symm.trans hh

theorem expectation_product (ν : CriticalState) (hR : 1 < R)
    [Fintype ι] (p : ι → Site) (f : ι → SpinConfiguration → ℝ)
    (hf : ∀ i, SpinLocal (stencil (p i)) (f i))
    (hp : ∀ i j, i ≠ j → 2 * R ≤ latticeRadius (p i - p j)) :
    (∫ σ, ∏ i, f i σ ∂ν.val.toMeasure) =
      ∫ σ, ∏ i, forecast ν R (p i) (f i) σ ∂ν.val.toMeasure := by
  simpa only [one_mul] using replace_product ν hR Finset.univ p f hf
    (show SpinLocal ∅ (fun _ => 1) from fun _ _ _ => rfl) (by simp)
    (fun i _ j _ => hp i j)

def stress (ℓ : ℝ × ℝ) (a : ℝ) (p : Site) (A : Tensor) (σ : SpinConfiguration) : ℝ :=
  contract A (latticeTensor ℓ σ p) / a ^ 3

def magnetic (z : ℝ → NormalizationFactor) (a : ℝ) (q : Site) (σ : SpinConfiguration) : ℝ :=
  (z a : ℝ) * spinValue σ q

theorem stress_local (ℓ : ℝ × ℝ) (a : ℝ) (p : Site) (A : Tensor) :
    SpinLocal (stencil p) (stress ℓ a p A) := by
  intro σ τ h
  have ht : latticeTensor ℓ σ p = latticeTensor ℓ τ p :=
    Matrix.ext fun i j => tensor_local ℓ p i j σ τ h
  rw [stress, stress, ht]

theorem magnetic_local (z : ℝ → NormalizationFactor) (a : ℝ) (q : Site) :
    SpinLocal (stencil q) (magnetic z a q) := by
  intro σ τ h
  have hq : q ∈ stencil q := by simp [mem_stencil, latticeRadius_eq_zero.mpr rfl]
  simp only [magnetic, spinValue, h q hq]

variable {k m : ℕ}

def raw (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ) (a : ℝ)
    (p : Fin k → Site) (q : Fin m → Site) (A : Fin k → Tensor) :
    Fin k ⊕ Fin m → SpinConfiguration → ℝ :=
  Sum.elim (fun i => stress ℓ a (p i) (A i)) (fun j => magnetic z a (q j))

theorem raw_local (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ) (a : ℝ)
    (p : Fin k → Site) (q : Fin m → Site) (A : Fin k → Tensor) (i : Fin k ⊕ Fin m) :
    SpinLocal (stencil (Sum.elim p q i)) (raw z ℓ a p q A i) := by
  cases i with
  | inl i => exact stress_local ℓ a (p i) (A i)
  | inr j => exact magnetic_local z a (q j)

theorem lattice_eq (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ) (a : ℝ)
    (p : Fin k → Site) (q : Fin m → Site) (A : Fin k → Tensor) :
    latticeMoment ν z ℓ a p q A =
      ∫ σ, ∏ i, raw z ℓ a p q A i σ ∂ν.val.toMeasure := by
  simp only [latticeMoment, Fintype.prod_sum_type, raw, Sum.elim_inl, Sum.elim_inr, stress, magnetic]

end StressTensor.Joint
end
