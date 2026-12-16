module

public import UniqueCFT.Observation.CellGrid
public import UniqueCFT.Observation.Entropy.UpperLimit
import Mathlib.Algebra.Order.Archimedean.Basic

/-! Truncated tests in the microscopic limit. At fixed observation
parameters, only finitely many dyadic radii occur. Thus a different
microscopic cutoff per truncation is harmless. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation

open MeasureTheory Filter

/-- Every radius is at least one mesh width. Hence one only needs a
finite collection of off-centre balls for a fixed cell. -/
theorem Scale.finite_testRadius (s : Scale) : {u | s.TestRadius u}.Finite := by
  obtain ⟨k, hk⟩ := pow_unbounded_of_one_lt (2 * s.N) (by norm_num : (1 : ℝ) < 2)
  apply ((Finset.range k).finite_toSet.image (fun n => 2 / layerRadius n)).subset
  intro u hu
  have hm := Scale.TestRadius.mesh_le hu
  obtain ⟨n, he⟩ := hu.2
  refine ⟨n, Finset.mem_range.mpr ?_, he.symm⟩
  rw [he] at hm
  rw [div_le_div_iff₀ s.N_pos (zero_lt_one.trans_le (layerRadius_one_le n)), one_mul] at hm
  exact lt_of_not_ge fun hn => (hk.trans_le
    (pow_le_pow_right₀ (by norm_num : (1 : ℝ) ≤ 2) hn)).not_ge hm

variable {s : Scale} {P Q C : ℝ}

/-- A single bound for removing the entire test in each ball controls
the annular differences as well. Only the harmless factor 1 + 2^β is lost. -/
theorem CoreMoment.of_ball {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    {F : Ω → ℝ} {G : ℝ → Ω → ℝ}
    (hq : Q * (1 + (2 : ℝ) ^ s.β) ≤ P) (h0 : G 2 = 0)
    (h : ∀ u, s.TestRadius u → L2Bound μ (fun x => F x - G u x) (Q * u ^ s.β)) :
    CoreMoment s μ F G P C := by
  have hf := (h 2 (.two _)).memLp
  simp only [h0, Pi.zero_apply, sub_zero] at hf
  have hQ : 0 ≤ Q := nonneg_of_mul_nonneg_left (h 2 (.two _)).nonneg (by positivity)
  have hQP : Q ≤ P :=
    (le_mul_of_one_le_right hQ (le_add_of_nonneg_right (by positivity))).trans hq
  refine ⟨?_, h0, ?_, ?_⟩
  · intro u hu
    exact (memLp_congr_ae (.of_forall fun x => sub_sub_cancel (F x) (G u x))).mp
      (hf.sub (h u hu).memLp)
  · intro u hu
    exact ((h u hu).mono (mul_le_mul_of_nonneg_right hQP (Real.rpow_nonneg hu.pos.le _))).integral_le
  · intro u hu _ hu1
    have hs := (h (2 * u) (hu.double hu1)).sub (h u hu)
    have he : Q * (2 * u) ^ s.β + Q * u ^ s.β ≤ P * u ^ s.β := by
      rw [Real.mul_rpow (by norm_num) hu.pos.le]
      apply le_trans (le_of_eq _) (mul_le_mul_of_nonneg_right hq (Real.rpow_nonneg hu.pos.le _))
      ring
    exact ((hs.mono he).congr (.of_forall fun x => by dsimp; ring)).integral_le

variable {ι : Type*} {Ω : ι → Type*} [∀ i, MeasurableSpace (Ω i)] {l : Filter ι}
    {μ : ∀ i, Measure (Ω i)} {F : ∀ i, Ω i → ℝ} {G : ∀ i, ℝ → Ω i → ℝ}

/-- From separate microscopic upper limits to a simultaneous core bound
for the actual linear observations. -/
theorem eventually_coreMoment
    (hq : Q * (1 + (2 : ℝ) ^ s.β) < P) (h0 : ∀ᶠ i in l, G i 2 = 0)
    (h : ∀ u, s.TestRadius u →
      LimL2Bound l μ (fun i x => F i x - G i u x) (Q * u ^ s.β)) :
    ∀ᶠ i in l, CoreMoment s (μ i) (F i) (G i) P C := by
  have hd : 0 < 1 + (2 : ℝ) ^ s.β := by positivity
  have hh : ∀ᶠ i in l, ∀ u, s.TestRadius u →
      L2Bound (μ i) (fun x => F i x - G i u x) (P / (1 + (2 : ℝ) ^ s.β) * u ^ s.β) := by
    apply (eventually_all_finite s.finite_testRadius).mpr
    intro u hu
    exact (h u hu).eventually (mul_lt_mul_of_pos_right ((lt_div_iff₀ hd).mpr hq)
      (Real.rpow_pos_of_pos (Scale.TestRadius.pos hu) _))
  filter_upwards [h0, hh] with i he hi
  exact CoreMoment.of_ball (div_mul_cancel₀ P hd.ne').le he hi

end UniqueCFT.Observation
end
