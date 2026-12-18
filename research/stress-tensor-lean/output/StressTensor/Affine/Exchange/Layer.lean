module

public import StressTensor.Affine.Exchange.Budget

/-! A weighted sum of nested truncation differences suffices. The full
column is only inserted once. Its first absolute moment is not multiplied
by the number of truncations. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Exchange

open MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT.Mixing (SpinLocal shiftReading)
open UniqueCFT.Report.Response (size size_nonneg)
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)
open ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid (translate translate_zero)

variable {ι : Type*} [Fintype ι] {x : ι → Site}
    {ν : CriticalState} {b t : ℕ} {G : Reading} {T : Finset Site} {y : Site}
    {K C p s R B : ℝ} {ρ : Point 2 → ℝ}

/-- Differences over successive support radii. The first value of F
is the zero family. -/
def increment (F : ℕ → ι → Reading) (n : ℕ) (i : ι) := F (n+1) i - F n i

variable {F : ℕ → ι → Reading} {r : ℕ → ℕ} {N : ℕ}

/-- Both truncations can be integrated on the larger support. -/
theorem response_increment (h : ∀ n ≤ N, LocalColumn ν (r n) y x (F n))
    (hr : Monotone r) (hg : SpinLocal T G) (ρ : Point 2 → ℝ) (R : ℝ)
    {n : ℕ} (hn : n < N) :
    response ν ρ R x y (increment F n) G =
      response ν ρ R x y (F (n+1)) G - response ν ρ R x y (F n) G := by
  have hs : translate y (box (r n)) ⊆ translate y (box (r (n+1))) := by
    intro z hz
    rw [ConstructiveQFT.Model.Ising3D.ScalingLimit.Grid.mem_translate] at hz ⊢
    exact ConstructiveQFT.Model.Ising3D.ScalingLimit.mem_box_iff_latticeRadius_le.mpr
      ((ConstructiveQFT.Model.Ising3D.ScalingLimit.mem_box_iff_latticeRadius_le.mp hz).trans
        (hr (Nat.le_succ n)))
  rw [response, response, response, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [increment, pairing_sub ν ((h _ hn).support i)
    (((h n hn.le).support i).mono hs) hg, mul_sub]

theorem response_telescope (h : ∀ n ≤ N, LocalColumn ν (r n) y x (F n))
    (hr : Monotone r) (h0 : ∀ i, F 0 i = 0) (hg : SpinLocal T G)
    (ρ : Point 2 → ℝ) (R : ℝ) :
    response ν ρ R x y (F N) G = ∑ n ∈ Finset.range N, response ν ρ R x y (increment F n) G := by
  have he : response ν ρ R x y (F 0) G = 0 := by simp [response, h0, pairing]
  symm
  apply (Finset.sum_congr rfl fun n hn =>
    response_increment h hr hg ρ R (Finset.mem_range.mp hn)).trans
  exact (Finset.sum_range_sub (fun n => response ν ρ R x y (F n) G) N).trans (by rw [he, sub_zero])

/-- The input to the column bound is a weighted first absolute moment of
each radius difference. The factor d³ absorbs all localization losses. -/
theorem truncation_bound (gain : Gain ν b K p) (hx : Function.Injective x)
    (h : ∀ n ≤ N, LocalColumn ν (r n) y x (F n))
    (hr : Monotone r) (h0 : ∀ i, F 0 i = 0)
    (ht : ∀ n < N, 0 < r (n+1) ∧ b*r (n+1) ≤ t)
    (hg : SpinLocal T G) (hT : ∀ i ∈ T, t ≤ latticeRadius (i-y))
    (hc : WindowBound ρ C) (hs : 0 < s) (hR : 0 < R)
    {d : ℕ → ℝ} (hd : ∀ n < N, 1 ≤ d n ∧ (r (n+1) : ℝ)/t ≤ d n * (s/R))
    (hb : ∑ n ∈ Finset.range N, d n ^ 3 * cost ν s x y (increment F n) ≤ B) :
    |response ν ρ R x y (F N) G| ≤ 2*K*C*(s/R)^(p+2) * size ν G * B := by
  have hK := gain.pos
  have hC := hc.nonneg
  have hG := size_nonneg ν G
  rw [response_telescope h hr h0 hg]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (le_trans ?_
    (mul_le_mul_of_nonneg_left hb (by positivity)))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun n hn => ?_
  have hn' := Finset.mem_range.mp hn
  exact relative_layer gain ((h (n+1) hn').sub (h n hn'.le) (hr (Nat.le_succ n)) hx)
    (ht n hn').1 (ht n hn').2 hg hT hc hs hR (hd n hn').1 (hd n hn').2

/-- A translated column uses the identical cost. Only the separation
condition on G is transported to the column center. -/
theorem translated_bound (gain : Gain ν b K p) (hx : Function.Injective x)
    (h : ∀ n ≤ N, LocalColumn ν (r n) 0 x (F n))
    (hr : Monotone r) (h0 : ∀ i, F 0 i = 0)
    (ht : ∀ n < N, 0 < r (n+1) ∧ b*r (n+1) ≤ t)
    (hg : SpinLocal T G) (hT : ∀ i ∈ T, t ≤ latticeRadius (i-y))
    (hc : WindowBound ρ C) (hs : 0 < s) (hR : 0 < R)
    {d : ℕ → ℝ} (hd : ∀ n < N, 1 ≤ d n ∧ (r (n+1) : ℝ)/t ≤ d n * (s/R))
    (hb : ∑ n ∈ Finset.range N, d n ^ 3 * cost ν s x 0 (increment F n) ≤ B) :
    |response ν ρ R (fun i => x i + y) y (fun i => shiftReading y (F N i)) G| ≤
      2*K*C*(s/R)^(p+2) * size ν G * B := by
  refine truncation_bound gain (x := fun i => x i + y)
    (fun i j e => hx (add_right_cancel e))
    (F := fun n i => shiftReading y (F n i)) (fun n hn => (h n hn).shift y)
    hr (fun i => by rw [h0 i]; rfl) ht hg hT hc hs hR hd ?_
  refine (le_of_eq (Finset.sum_congr rfl fun n hn => ?_)).trans hb
  have hn' := Finset.mem_range.mp hn
  exact congrArg (d n ^ 3 * ·)
    (cost_shift ((h (n+1) hn').sub (h n hn'.le) (hr (Nat.le_succ n)) hx) s y)

end StressTensor.Affine.Exchange
end
