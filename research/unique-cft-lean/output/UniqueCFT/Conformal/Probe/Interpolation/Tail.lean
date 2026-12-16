module

public import UniqueCFT.Conformal.Probe.Interpolation.Motion
public import UniqueCFT.Conformal.Probe.Trim
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-! Both endpoint tails are charged to the same physical kernel.
The position maps at t = 0 and t = 1 can move the exceptional sets,
but the common spatial buffer absorbs both motions. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Probe.Patch

open MeasureTheory MeasureTheory.Measure Set Filter Observation.Collision

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X] [MeasurableSpace X]
  [BorelSpace X] [FiniteDimensional ℝ X] (μ : Measure X) [IsAddHaarMeasure μ]
  {D U : Set X} {f g : X → X} {A B : X → X →L[ℝ] X} {H r t ε : ℝ} {n : ℕ}
  (P : Patch D U f g A B H)

include P

section One

variable {Y : Type*} [MeasurableSpace Y] (ρ : Measure Y)

theorem tail_pullback (ht : t ∈ Icc (0 : ℝ) 1) (r : ℝ) (n : ℕ) :
    Pullback
      ((ρ.prod (locations (μ.restrict U) n)).restrict (univ ×ˢ safe U n r)ᶜ)
      ((ρ.prod (locations (μ.restrict (f '' U)) n)).restrict
        (univ ×ˢ safe (f '' U) n (2*r))ᶜ)
      (fun z => (z.1, positions (line f g) z.2 t)) (((2 : ℝ) ^ Module.finrank ℝ X) ^ n) := by
  refine ((P.endpoint μ ht n).prod_left ρ).restrict
    (MeasurableSet.univ.prod (measurable_safe _ _ _)).compl ?_
  have h₁ : ∀ᵐ x ∂locations (μ.restrict U) n, x ∈ univ.pi (fun _ => U) := by
    unfold locations
    rw [← Measure.restrict_pi_pi]
    exact ae_restrict_mem (MeasurableSet.univ_pi fun _ => P.isOpen.measurableSet)
  filter_upwards [quasiMeasurePreserving_snd.ae h₁] with z hz
  intro hout hin
  exact hout ⟨mem_univ _, P.reverse_safe ht hz hin.2⟩

theorem displacement_tail {F : Y → (Fin n → X) → ℝ}
    (hi : MemLp (fun z => F z.1 z.2) 2 (ρ.prod (locations (μ.restrict (f '' U)) n)))
    (ht : (∫ z in (univ ×ˢ safe (f '' U) n (2*r))ᶜ, F z.1 z.2 ^ 2
      ∂ρ.prod (locations (μ.restrict (f '' U)) n)) ≤ ε) :
    (∫ z in (univ ×ˢ safe U n r)ᶜ, displacement F (positions (line f g)) z ^ 2
      ∂ρ.prod (locations (μ.restrict U) n)) ≤
      4 * (((2 : ℝ) ^ Module.finrank ℝ X) ^ n) * ε := by
  let ν := (ρ.prod (locations (μ.restrict U) n)).restrict (univ ×ˢ safe U n r)ᶜ
  let R (t : ℝ) (z : Y × (Fin n → X)) := F z.1 (positions (line f g) z.2 t)
  have h (t : ℝ) (ht' : t ∈ Icc (0 : ℝ) 1) : MemLp (R t) 2 ν ∧
      (∫ z, R t z ^ 2 ∂ν) ≤ ((2 : ℝ) ^ Module.finrank ℝ X) ^ n * ε := by
    have hp := P.tail_pullback μ ρ ht' r n
    obtain ⟨ha, hb⟩ := hp.square (hi.restrict _)
    exact ⟨ha, hb.trans (mul_le_mul_of_nonneg_left ht hp.nonneg)⟩
  obtain ⟨hi₀, h₀⟩ := h 0 (left_mem_Icc.mpr zero_le_one)
  obtain ⟨hi₁, h₁⟩ := h 1 (right_mem_Icc.mpr zero_le_one)
  change (∫ z, (R 1 z - R 0 z) ^ 2 ∂ν) ≤ _
  have hi' := (hi₁.integrable_sq.add hi₀.integrable_sq).const_mul 2
  refine (integral_mono (hi₁.sub hi₀).integrable_sq hi' ?_).trans ?_
  · intro z
    simp only [Pi.add_apply, Pi.sub_apply]
    nlinarith [sq_nonneg (R 1 z + R 0 z)]
  · simp only [Pi.add_apply]
    rw [integral_const_mul, integral_add hi₁.integrable_sq hi₀.integrable_sq]
    linarith

end One

variable {ι : Type*} {l : Filter ι} {Y : ι → Type*} [∀ i, MeasurableSpace (Y i)]
    {ρ : ∀ i, Measure (Y i)}
    {F : ∀ i, Y i → (Fin n → X) → ℝ}

theorem select_buffer
    (hi : ∀ᶠ i in l, MemLp (fun z => F i z.1 z.2) 2
      ((ρ i).prod (locations (μ.restrict (f '' U)) n)))
    (hs : SmallTails l ρ (μ.restrict (f '' U)) (f '' U) F) (hε : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ᶠ i in l,
      (∫ z in (univ ×ˢ safe U n r)ᶜ, displacement (F i) (positions (line f g)) z ^ 2
        ∂(ρ i).prod (locations (μ.restrict U) n)) ≤ ε := by
  let J := 4 * ((2 : ℝ) ^ Module.finrank ℝ X) ^ n
  have hJ : 0 < J := by unfold J; positivity
  obtain ⟨d, hd, hu⟩ := hs (ε / J) (div_pos hε hJ)
  refine ⟨d / 2, half_pos hd, ?_⟩
  filter_upwards [hi, hu (2 * (d / 2)) (by positivity) (by linarith)] with i hfi hti
  exact (P.displacement_tail μ (ρ i) hfi hti).trans_eq (mul_div_cancel₀ _ hJ.ne')

end UniqueCFT.Probe.Patch
end
