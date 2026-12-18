module

public import StressTensor.Contact.SpinGram
public import UniqueCFT.Lattice.Overlap.Scale
import UniqueCFT.Lattice.Observation.CellSupport
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! A uniform discrete squared bound on all magnetic tuples in a bounded
physical region, paired against one square-integrable local reading.
No collision cutoff among the magnetic points is used. -/

@[expose] public section
noncomputable section
namespace StressTensor.Contact

open MeasureTheory UniqueCFT.Mixing
open QFTModel.Ising3D
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius spinCorrelation axialCorrelation)

variable {ν : CriticalState} {V : Type} [Fintype V] {U : Finset Site}

/-- Cardinality and integrated spin bubble, at mesh a, for a specified window. -/
structure Window (ν : CriticalState) (D a : ℝ) (x : V → Site) : Prop where
  positive : 0 < D
  mesh : 0 < a
  card : (Fintype.card V : ℝ) ≤ D * (1 / a)^3
  rows : ∀ i, (∑ j, spinCorrelation ν (x j - x i)^2) ≤
    D * (1/a)^3 * axialCorrelation ν ⌊1/a⌋₊ ^ 2

theorem window_exists (ν : CriticalState) {R : ℝ} (hR : 0 < R) :
    ∃ D > 0, ∀ {a : ℝ}, 0 < a → a ≤ 1 → ∀ {V : Type} [Fintype V] (x : V → Site),
      Function.Injective x → (∀ i j, dist (latticePoint a (x j)) (latticePoint a (x i)) ≤ R) →
        Window ν D a x := by
  obtain ⟨D, hd, hw⟩ := UniqueCFT.Overlap.window_bounds.{0} ν R hR
  refine ⟨D, hd, ?_⟩
  intro a ha ha' V _ x hx he
  have hr (i j : V) : (latticeRadius (x j - x i) : ℝ) ≤ R * (1/a) := by
    rw [← mul_div_assoc, mul_one, le_div_iff₀' ha, ← UniqueCFT.Observation.site_distance ha]
    exact he i j
  obtain ⟨hc, ht⟩ := hw _ ((one_le_div ha).mpr ha') x hx hr
  exact ⟨hd, ha, hc, ht⟩

variable {D a : ℝ} {x : V → Site}

theorem Window.translate (h : Window ν D a x) (o : Site) :
    Window ν D a (fun i => x i - o) := by
  refine ⟨h.positive, h.mesh, h.card, fun i => ?_⟩
  simpa only [sub_sub_sub_cancel_right] using h.rows i

theorem Window.total (h : Window ν D a x) :
    (∑ i, ∑ j, spinCorrelation ν (x j - x i)^2) ≤
      (D * (1 / a)^3 * axialCorrelation ν ⌊1 / a⌋₊)^2 := by
  have ha := h.mesh
  have hd := h.positive
  refine (Finset.sum_le_sum (s := Finset.univ) (fun i _ => h.rows i)).trans ?_
  rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  exact (mul_le_mul_of_nonneg_right h.card
    (by positivity : 0 ≤ D * (1 / a)^3 * axialCorrelation ν ⌊1 / a⌋₊ ^ 2)).trans_eq (by ring)

/-- The shell reading appears only through its ordinary squared norm. -/
theorem Window.magnetic (h : Window ν D a x) (m : ℕ)
    {F : SpinConfiguration → ℝ} (hF : SpinLocal U F) :
    (∑ p : Fin m → V, (∫ σ, F σ * spinWord (x ∘ p) σ ∂ν.val.toMeasure)^2) ≤
      (∫ σ, F σ ^ 2 ∂ν.val.toMeasure) *
        (wickCost m * (D * (1 / a)^3 * axialCorrelation ν ⌊1 / a⌋₊)^m) := by
  classical
  have hG (p : Fin m → V) : SpinLocal (Finset.univ.image x) (spinWord (x ∘ p)) :=
    spinWord_local fun _ => Finset.mem_image_of_mem _ (Finset.mem_univ _)
  refine (gram_sum ν Finset.univ hF (fun p _ => hG p)).trans ?_
  apply mul_le_mul_of_nonneg_left _ (integral_nonneg fun _ => sq_nonneg _)
  have hd := h.positive
  have ha := h.mesh
  have hW := wickCost_nonneg m
  have hq := UniqueCFT.Overlap.axial_pos ν (1/a)
  have hpos : 0 ≤ wickCost m * (D * (1 / a)^3 * axialCorrelation ν ⌊1 / a⌋₊)^m := by
    positivity
  refine (Real.sqrt_le_iff.mpr ⟨hpos,(spin_gram ν m x).trans ?_⟩)
  rw [mul_pow, ← pow_mul, Nat.mul_comm m, pow_mul]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h.total m) (sq_nonneg _)

end StressTensor.Contact
end
