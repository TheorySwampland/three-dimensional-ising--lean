module

public import StressTensor.Affine.Exchange.Slice

/-! The total radius budget is bounded independently of both cutoffs.
The power p comes from the underlying Ising state and not from the choice
of the constants in the localization hypotheses. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open UniqueCFT.Mixing (SpinLocal shiftReading)
open UniqueCFT.Report.Response (size size_nonneg)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {ν : CriticalState} {s t : ℕ} {A : Tensor} {B : ℝ}

def allowance (B : ℝ) := 8^3 * 6250 * B * latticeMass * radiusMass

theorem allowance_nonneg (hB : 0 ≤ B) : 0 ≤ allowance B := by
  have := latticeMass_nonneg
  have := radiusMass_nonneg
  unfold allowance
  positivity

theorem row_injective (m : Mode) (ht : 0 < t) (L : ℕ) :
    Function.Injective (fun i : ↥(box L) => m.step t • i.val) :=
  fun _ _ e => Subtype.ext (site_multiple_injective (m.step_pos ht) e)

theorem slice_column (ν : CriticalState) (m : Mode) (hs : Odd s) (ht : Odd t)
    (A : Tensor) (n L : ℕ) :
    LocalColumn ν (n*t) 0 (fun i : ↥(box L) => m.step t • i.val)
      (fun i => slice ν m s t A n i.val) := by
  have he : LocalColumn ν (n*t) 0 (fun i : ↥(box L) => m.step t • i.val)
      (fun i => entry ν m (box (n*t)) s t A (m.step t • i.val)) := by
    cases m
    · simp only [Mode.step, one_smul, entry_grid]
      exact grid_column ν _ hs ht _ A L
    exact precision_column ν _ ht _ _ A L
  by_cases hn : n = 0
  · simpa only [slice, ite_eq_left hn, sub_self] using
      (he.sub he le_rfl (row_injective m ht.pos L))
  simpa only [slice, ite_eq_right hn] using he

private theorem cost_entry {n d a : ℝ} (hn : 0 < n) (hd : 0 ≤ d) (ha : 0 ≤ a)
    (he : n^5 * (1 + d)^7 * a ≤ 6250 * B) :
    (8*n)^3 * ((d + d^2) * a) ≤ (8^3 * 6250 * B * (1/n^2)) * (1/(1+d)^5) := by
  rw [← mul_div_assoc, mul_one, ← mul_div_assoc, mul_one, div_div,
    le_div_iff₀ (by positivity)]
  calc
    _ ≤ (8*n)^3 * ((1+d)^2 * a) * (n^2 * (1+d)^5) := by
      gcongr
      nlinarith
    _ = 8^3 * (n^5 * (1+d)^7 * a) := by ring
    _ ≤ 8^3 * (6250 * B) := mul_le_mul_of_nonneg_left he (by norm_num)
    _ = _ := by ring

variable {m : Mode} {F : ℕ → Site → Reading}

theorem WeightedRows.budget (h : WeightedRows ν m t B F) (ht : 0 < t) (N L : ℕ) :
    ∑ n ∈ Finset.range N, (8*((n+1:ℕ):ℝ))^3 *
      cost ν t (fun i : ↥(box L) => m.step t • i.val) 0
        (increment (fun n i => F n i.val) n) ≤ allowance B * m.mass t := by
  have hB := h.nonneg
  have hM := latticeMass_nonneg
  have hT := m.mass_nonneg t
  calc
    _ ≤ ∑ n ∈ Finset.range N, (8^3 * 6250 * B * (1 / ((n+1:ℕ):ℝ)^2)) *
        (latticeMass * m.mass t) := by
      apply Finset.sum_le_sum
      intro n _
      apply le_trans _ (mul_le_mul_of_nonneg_left (distance_sum m ht (box L)) (by positivity))
      rw [cost, Finset.mul_sum, ← Finset.sum_coe_sort (box L), Finset.mul_sum]
      exact Finset.sum_le_sum fun i _ => cost_entry (by positivity) (distance_nonneg m t i.val)
        (size_nonneg ν _) (h.increment_bound ht n i.val)
    _ = (8^3 * 6250 * B * (latticeMass * m.mass t)) *
        ∑ n ∈ Finset.range N, 1 / ((n+1:ℕ):ℝ)^2 := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl (fun _ _ => by ring)
    _ ≤ (8^3 * 6250 * B * (latticeMass * m.mass t)) * radiusMass :=
      mul_le_mul_of_nonneg_left (radius_sum N) (by positivity)
    _ = _ := by unfold allowance; ring

variable {y : Site} {R K p C : ℝ} {b q N : ℕ} {G : Reading}
    {T : Finset Site} {ρ : Point 2 → ℝ}

theorem WeightedRows.column_bound (h : WeightedRows ν m t B F)
    (hp : 0 < t) (gain : Gain ν b K p) (hc : WindowBound ρ C)
    (hR : 0 < R) (hq : R ≤ 8 * q) (hscale : b*(N*t) ≤ q)
    (hg : SpinLocal T G) (hT : ∀ i ∈ T, q ≤ latticeRadius (i-y)) (L : ℕ)
    (hl : ∀ n, LocalColumn ν (n*t) 0 (fun i : ↥(box L) => m.step t • i.val)
      (fun i => F n i.val)) :
    |response ν ρ R (fun i : ↥(box L) => m.step t • i.val + y) y
      (fun i => shiftReading y (F N i.val)) G| ≤
      2*K*C*((t:ℝ)/R)^(p+2) * size ν G * (allowance B * m.mass t) := by
  have he : 0 < (q:ℝ) := by linarith
  have hj (n : ℕ) : ((n+1)*t:ℕ) / (q:ℝ) ≤ 8*((n+1:ℕ):ℝ) * ((t:ℝ)/R) := by
    rw [Nat.cast_mul, ← mul_div_assoc, div_le_div_iff₀ he hR]
    exact (mul_le_mul_of_nonneg_left hq (by positivity : 0 ≤ ((n+1:ℕ):ℝ) * t)).trans_eq
      (by ring)
  exact translated_bound gain (row_injective m hp L)
    (r := fun n => n*t) (N := N) (fun n _ => hl n)
    (fun _ _ hv => Nat.mul_le_mul_right _ hv) (fun i => h.zero i.val)
    (fun n hn => ⟨Nat.mul_pos (Nat.succ_pos n) hp,
      (Nat.mul_le_mul_left _ (Nat.mul_le_mul_right _ hn)).trans hscale⟩)
    hg hT hc (by positivity : 0 < (t:ℝ)) hR (d := fun n => 8 * ((n+1:ℕ):ℝ))
    (fun n _ => ⟨by rw [Nat.cast_succ]; linarith [Nat.cast_nonneg (α := ℝ) n], hj n⟩)
    (h.budget hp N L)

/-- The Taylor and parity estimate for a physical finite column. The
truncation is exactly Nt in lattice units. The spacing of row centers
is one in the grid comparison and t in the precision comparison. -/
theorem Decay.column_bound (h : Decay ν A s t B) (m : Mode)
    (hs : Odd s) (ht : Odd t) (gain : Gain ν b K p) (hc : WindowBound ρ C)
    (hR : 0 < R) (hq : R ≤ 8 * q) (hN : 0 < N) (hscale : b*(N*t) ≤ q)
    (hg : SpinLocal T G) (hT : ∀ i ∈ T, q ≤ latticeRadius (i-y)) (L : ℕ) :
    |response ν ρ R (fun i : ↥(box L) => m.step t • i.val + y) y
      (fun i => shiftReading y (entry ν m (box (N*t)) s t A (m.step t • i.val))) G| ≤
      2*K*C*((t:ℝ)/R)^(p+2) * size ν G * (allowance B * m.mass t) := by
  have hu := (h.weighted m).column_bound ht.pos gain hc hR hq hscale hg hT L
    (fun n => slice_column ν m hs ht A n L)
  simpa only [slice, ite_eq_right hN.ne'] using hu

end StressTensor.Affine.Exchange
end
