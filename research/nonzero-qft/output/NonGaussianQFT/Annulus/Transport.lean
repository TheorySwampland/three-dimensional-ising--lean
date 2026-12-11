module

public import NonGaussianQFT.Annulus.TransportKeep
public import NonGaussianQFT.Annulus.Move
import NonGaussianQFT.Annulus.BudgetBlock
import NonGaussianQFT.Annulus.Mass
import NonGaussianQFT.Annulus.Visit

/-! Displacing the near endpoint in a block of annuli. Translate the
source experiment back to its original anchor. The far endpoint is then
controlled by reflection, and the shifted marks by first visits in the
unshifted prefix experiments. -/

@[expose] public section
noncomputable section
namespace ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus

open Grid

/-- Flatness controls the first visits through the mass of the fourfold box. -/
private theorem first_sum_le (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν)
    (m : Mark) (x b : Site) (r : ℕ) (hf : m.Flat x b r) :
    (∑ w ∈ translate x (box (4 * r)), m.first x b w) ≤
      2 * m.long x b * ∑ w ∈ translate x (box (4 * r)), spinCorrelation ν (w - x) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun w hw => (m.first_le ν h x b w).trans ?_
  have hw' := mem_box_iff_latticeRadius_le.mp (mem_translate.mp hw)
  rw [mul_comm (2 * m.long x b)]
  exact mul_le_mul_of_nonneg_left (hf.bounds hw').2 (ν.spinCorrelation_nonneg _)

private theorem exists_block_shift_bound (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x b z : Site) (r : ℕ → ℕ) (j : ℕ),
      (∀ l < j, 0 < r l) → (∀ l < j, (block ν x r l).Flat x b (r l)) →
      (∀ l < j, latticeRadius z ≤ r l) →
      |(block ν (x - z) r j).long x b - (block ν x r j).long x b| ≤
        C * ∑ l ∈ Finset.range j, (block ν x r l).long x b * ((latticeRadius z : ℝ) / r l) := by
  obtain ⟨C, hC, hmass⟩ := exists_four_box_mass_le ν
  refine ⟨6 * C, by positivity, ?_⟩
  intro x b z r j hr hf hz
  refine (block_long_shift_le_visits ν h x b z r j hr hz).trans ?_
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun l hl => ?_
  have hlt := Finset.mem_range.mp hl
  let m := block ν x r l
  have hm := m.long_nonneg ν h x b
  have hvis := (first_sum_le ν h m x b (r l) (hf l hlt)).trans
    (mul_le_mul_of_nonneg_left (hmass x (r l) (hr l hlt)) (by positivity))
  refine (mul_le_mul_of_nonneg_left hvis (shiftCost_nonneg ν z (r l))).trans_eq ?_
  have hχ := ν.boxSusceptibility_pos (r l)
  dsimp only [shiftCost, m]
  field_simp
  ring

/-- Average the reflection estimate for a deterministic set over the marks
of a translated block. Only the total expected pin charge enters. -/
private theorem exists_block_endpoint_bound (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 0 < s → ∀ (i : Fin 3) (x : Site), (s : ℤ) ≤ 4 * x i →
      ∀ (r : ℕ → ℕ) (j : ℕ), (∀ l < j, 0 < r l ∧ 128 * r l ≤ s) →
      ∀ z : Site, 128 * latticeRadius z ≤ s →
        let m := block ν (x - z) r j
        |m.long x (reflectSite i x - z) - m.long x (reflectSite i x)| ≤
          C * pin ν i x * (Real.sqrt ((latticeRadius z : ℝ) / s) +
            ∑ l ∈ Finset.range j, (r l : ℝ) / s) := by
  obtain ⟨A, hA, hmove⟩ := exists_survivalLimit_move ν h
  obtain ⟨B, hB, hbudget⟩ := exists_block_budget ν
  refine ⟨A * (1 + B), by positivity, ?_⟩
  intro s hs i x hx r j hr z hz m
  obtain ⟨hside, hcost⟩ := hbudget s hs i x hx r j hr z hz
  let R := Real.sqrt ((latticeRadius z : ℝ) / s)
  let T := ∑ l ∈ Finset.range j, (r l : ℝ) / s
  have hR : 0 ≤ R := Real.sqrt_nonneg _
  have hT : 0 ≤ T := Finset.sum_nonneg fun _ _ => by positivity
  have hp := pin_pos ν i x
  rw [m.long_eq ν h, m.long_eq ν h]
  refine (m.abs_avg_sub_le (H := fun W => A * pin ν i x * (R + ∑ w ∈ W, pin ν i w))
    (fun W hw => hmove s hs i x hx z (by omega) W fun w hW => hside w (hw hW))).trans ?_
  rw [m.avg_const_mul, m.avg_add, m.avg_const]
  change A * pin ν i x * (R + m.charge (pin ν i)) ≤ A * (1 + B) * pin ν i x * (R + T)
  calc
    _ ≤ A * pin ν i x * ((1 + B) * (R + T)) := by
      apply mul_le_mul_of_nonneg_left _ (by positivity)
      change m.charge (pin ν i) ≤ B * T at hcost
      linarith only [hcost, hT, mul_nonneg hB.le hR]
    _ = _ := by ring

/-- Uniform transport estimate for an arbitrary sequence of shell radii.
Only the preceding shells have to satisfy flatness at their own scales. -/
theorem exists_transport (ν : CriticalState) (h : ¬ HasSupervolumeSusceptibility ν) :
    ∃ C : ℝ, 0 < C ∧ ∀ s : ℕ, 0 < s → ∀ (i : Fin 3) (x : Site), (s : ℤ) ≤ 4 * x i →
      ∀ (r : ℕ → ℕ) (j : ℕ), (∀ l < j, 0 < r l ∧ 128 * r l ≤ s) →
      (∀ l < j, (block ν x r l).Flat x (reflectSite i x) (r l)) →
      ∀ z : Site, 128 * latticeRadius z ≤ s → (∀ l < j, latticeRadius z ≤ r l) →
        let b := reflectSite i x
        let p := fun l => (block ν x r l).long x b
        |(block ν x r j).long (x + z) b - p j| ≤
          C * pin ν i x * (Real.sqrt ((latticeRadius z : ℝ) / s) +
            ∑ l ∈ Finset.range j, (r l : ℝ) / s) +
          C * ∑ l ∈ Finset.range j, p l * ((latticeRadius z : ℝ) / r l) := by
  obtain ⟨A, hA, hfar⟩ := exists_block_endpoint_bound ν h
  obtain ⟨B, hB, hnear⟩ := exists_block_shift_bound ν h
  refine ⟨A + B, by positivity, ?_⟩
  intro s hs i x hx r j hr hf z hz hz' b p
  rw [block_long_translate ν h]
  refine (abs_sub_le _ ((block ν (x - z) r j).long x b) _).trans
    (add_le_add ((hfar s hs i x hx r j hr z hz).trans ?_)
      ((hnear x b z r j (fun l hl => (hr l hl).1) hf hz').trans ?_))
  · exact mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hB.le) (pin_pos ν i x).le)
      (add_nonneg (Real.sqrt_nonneg _) (Finset.sum_nonneg fun _ _ => by positivity))
  · exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_left hA.le)
      (Finset.sum_nonneg fun l _ => mul_nonneg ((block ν x r l).long_nonneg ν h x b) (by positivity))

end ConstructiveQFT.Model.Ising3D.ScalingLimit.Annulus
end
