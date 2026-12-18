module

public import StressTensor.Affine.Collision.Finite
public import UniqueCFT.Lattice.Mirror.Cylinder
public import StressTensor.Center
import Mathlib.Tactic.Abel

/-! The subtraction by the finite mean has a limit in every exterior
pairing. In the critical state its limit is antisymmetric by translation,
including pairs without a lattice midpoint. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Collision

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open UniqueCFT UniqueCFT.Lattice.Collision UniqueCFT.Mixing UniqueCFT.Contact
open IsingI.Harnack IsingI.BoxHit

open Filter MeasureTheory
open scoped Topology

/-- A finite reading with a fixed local limit, tested against any
cylinder. It may depend on the size of the ambient free box. -/
def Converges (ν : CriticalState) (f : ∀ N : ℕ, Test (box N))
    (F : SpinConfiguration → ℝ) : Prop :=
  ∀ {S : Finset Site} {H : SpinConfiguration → ℝ}, SpinLocal S H →
    Tendsto (fun N => expectation (box N) (fun σ => f N σ * restrictSpin N H σ)) atTop
      (𝓝 (∫ σ, F σ * H σ ∂ν.val.toMeasure))

/-- A fixed cylinder represented exactly in every sufficiently large
free box. -/
structure Exact (f : ∀ N : ℕ, Test (box N)) (F : SpinConfiguration → ℝ) : Prop where
  cylinder : ∃ S, SpinLocal S F
  eventual : ∀ᶠ N : ℕ in atTop, f N = restrictSpin N F

variable {ν : CriticalState} {f g : ∀ N : ℕ, Test (box N)}
    {F G : SpinConfiguration → ℝ}

theorem Exact.mul (h : Exact f F) (k : Exact g G) :
    Exact (fun N σ => f N σ * g N σ) (fun σ => F σ * G σ) := by
  obtain ⟨S, hs⟩ := h.cylinder
  obtain ⟨T, ht⟩ := k.cylinder
  refine ⟨⟨S ∪ T, (hs.mono Finset.subset_union_left).mul
    (ht.mono Finset.subset_union_right)⟩, ?_⟩
  filter_upwards [h.eventual, k.eventual] with N hn kn
  rw [hn, kn]
  rfl

theorem Exact.limit (h : Exact f F) (ν : CriticalState) : Converges ν f F := by
  obtain ⟨S, hs⟩ := h.cylinder
  intro T H ht
  refine (tendsto_box_pair ν hs ht).congr' ?_
  filter_upwards [h.eventual] with N hn
  rw [hn]
  rfl

theorem Converges.mean (h : Converges ν f F) :
    Tendsto (fun N => expectation (box N) (f N)) atTop (𝓝 (∫ σ, F σ ∂ν.val.toMeasure)) := by
  simpa only [restrictSpin, mul_one] using
    h (S := ∅) (H := fun _ => 1) (fun _ _ _ => rfl)

theorem Exact.center (h : Exact f F) (ν : CriticalState) :
    Converges ν (fun N σ => f N σ - expectation (box N) (f N))
      (fun σ => F σ - ∫ τ, F τ ∂ν.val.toMeasure) := by
  obtain ⟨S, hs⟩ := h.cylinder
  intro T H ht
  have hi := ((hs.mono (Finset.subset_union_left (s₂ := T))).mul
    (ht.mono Finset.subset_union_right)).integrable ν.val
  simp_rw [sub_mul]
  rw [integral_sub hi ((ht.integrable ν.val).const_mul _), integral_const_mul]
  refine (((h.limit ν) ht).sub ((Converges.mean (h.limit ν)).mul (tendsto_box_average ν ht))).congr
    fun N => ?_
  unfold expectation
  rw [DSS.average_sub, average_mul_scalar]
  rfl

theorem Converges.mul (h : Converges ν f F) (k : Exact g G) :
    Converges ν (fun N σ => f N σ * g N σ) (fun σ => F σ * G σ) := by
  obtain ⟨S, hs⟩ := k.cylinder
  intro T H ht
  simp_rw [mul_assoc]
  refine (h ((hs.mono (Finset.subset_union_left (s₂ := T))).mul
    (ht.mono Finset.subset_union_right))).congr' ?_
  filter_upwards [k.eventual] with N kn
  rw [kn]
  rfl

/-- Exterior pairing estimate for the true critical state. -/
def Exterior (ν : CriticalState) (x : Site) (r : ℕ)
    (F : SpinConfiguration → ℝ) (M : ℝ) : Prop :=
  ∀ {T : Finset Site} {H : SpinConfiguration → ℝ}, SpinLocal T H →
    (∀ i ∈ T, r ≤ latticeRadius (i - x)) →
    |∫ σ, F σ * H σ ∂ν.val.toMeasure| ≤ M * (∫ σ, |H σ| ∂ν.val.toMeasure)

variable {x y z e : Site} {r : ℕ} {M : ℝ}

theorem Converges.exterior (h : Converges ν f F)
    (hf : ∀ᶠ N : ℕ in atTop, SpinLocal (inside (box N) x r) (f N) ∧
      ∀ σ, |predict (box N) x r (f N) σ| ≤ M) : Exterior ν x r F M := by
  intro T H ht he
  refine le_of_tendsto_of_tendsto (h ht).abs ((tendsto_box_average ν ht.abs).const_mul M) ?_
  filter_upwards [hf] with N hn
  have ho := ht.restrict_outside he N
  rw [expectation, ← average_project_inside _ _ _ _ _ hn.1 ho]
  refine (abs_average_le _ _ _).trans ?_
  rw [← average_mul_scalar]
  refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun σ _ =>
    mul_le_mul_of_nonneg_left ?_ (DSS.mass_pos _ _ _).le) (DSS.part_pos _ _).le
  simp only [abs_mul]
  exact mul_le_mul_of_nonneg_right (hn.2 σ) (abs_nonneg _)

theorem spin_exact (x : Site) :
    Exact (fun N => spinAt (box N) x) (fun σ => spinValue σ x) := by
  refine ⟨⟨{x}, fun σ τ h => by simp only [spinValue, h x (Finset.mem_singleton_self _)]⟩, ?_⟩
  filter_upwards [eventually_subset_box {x}] with N hn
  have hx := hn (Finset.mem_singleton_self _)
  funext σ
  rw [spinAt_mem hx]
  simp only [restrictSpin, spinValue, extendSpin, dite_eq_left hx]
  rfl

def diff (x e : Site) (σ : SpinConfiguration) : ℝ := spinValue σ (x + e) - spinValue σ (x - e)

def product (x y e : Site) (σ : SpinConfiguration) : ℝ := diff x e σ * spinValue σ y

def mean (ν : CriticalState) (x y e : Site) : ℝ :=
  ∫ σ, product x y e σ ∂ν.val.toMeasure

def residual (ν : CriticalState) (x y e : Site) (σ : SpinConfiguration) : ℝ :=
  product x y e σ - mean ν x y e

theorem diff_exact (x e : Site) :
    Exact (fun N => step (box N) x e) (diff x e) := by
  refine ⟨⟨{x + e, x - e}, fun σ τ h => by
    simp only [diff, spinValue, h (x + e) (by simp), h (x - e) (by simp)]⟩, ?_⟩
  filter_upwards [(spin_exact (x + e)).eventual, (spin_exact (x - e)).eventual] with N hp hm
  unfold step
  rw [hp, hm]
  rfl

theorem product_exact (x y e : Site) :
    Exact (fun N => pairStep (box N) x y e) (product x y e) :=
  (diff_exact x e).mul (spin_exact y)

theorem fluct_converges (ν : CriticalState) (x y e : Site) :
    Converges ν (fun N => fluct (box N) x y e) (residual ν x y e) :=
  (product_exact x y e).center ν

theorem mean_eq (ν : CriticalState) (x y e : Site) :
    mean ν x y e = spinCorrelation ν (y - (x + e)) - spinCorrelation ν (y - (x - e)) := by
  simp only [mean, product, diff, sub_mul]
  change (∫ σ, QFTModel.Ising3D.spinValue σ (x + e) * QFTModel.Ising3D.spinValue σ y -
      QFTModel.Ising3D.spinValue σ (x - e) * QFTModel.Ising3D.spinValue σ y ∂ν.val.toMeasure) = _
  rw [integral_sub (integrable_pair ν _ _) (integrable_pair ν _ _)]
  exact congrArg₂ (· - ·) (spin_pair ν (x + e) y) (spin_pair ν (x - e) y)

theorem mean_skew (ν : CriticalState) (x y e : Site) :
    mean ν x y e = -mean ν y x e := by
  have hn (v : Site) : spinCorrelation ν (-v) = spinCorrelation ν v := by
    rw [← CriticalState.spinCorrelation_abs ν (-v)]
    simpa only [Pi.neg_apply, abs_neg] using CriticalState.spinCorrelation_abs ν v
  rw [mean_eq, mean_eq, neg_sub, show x - (y - e) = -(y - (x + e)) by abel,
    show x - (y + e) = -(y - (x - e)) by abel, hn, hn]

end StressTensor.Affine.Collision
end
