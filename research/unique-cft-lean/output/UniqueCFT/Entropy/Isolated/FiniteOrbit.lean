module

public import UniqueCFT.Entropy.Isolated.FiniteBudget
public import UniqueCFT.Entropy.Pulse.ThinRange
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

/-! Increasing the starting radius by four moves the bound to the
next tail of a convergent series. The same bound works for every
sufficiently shallow window at a fixed length. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Isolated

open Geometry.Pulse Pulse Sweep PulseWord.Algebra Set Filter MeasureTheory
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H} {R : ℝ} {g : ℕ → ℝ → ℝ}

theorem finiteOrbit (hΩ : ‖Ω‖ = 1) (hp : PlanarLocal M) (hv : PlanarRigid Ω M)
    (ho : OpenLimit M) (hg : ∀ n : ℕ, 0 ≤ g n (4^n*R))
    (ha : ∀ n : ℕ, FiniteAdjacent Ω M n (4^n*R) (g n (4^n*R)))
    (hc : Summable (fun n : ℕ => g n (4^n*R))) (j : ℕ) :
    FiniteBoundAt Ω M g (4^j*R) j := by
  apply finiteBoundAt_of_adjacent hΩ hp hv ho
  · intro n
    simpa only [pow_add,mul_assoc] using hg (n+j)
  · intro n
    rw [← mul_assoc,← pow_add]
    exact ha _
  · simpa only [pow_add,mul_assoc] using (summable_nat_add_iff j).mpr hc

theorem finiteSeries_shift (g : ℕ → ℝ → ℝ) (R : ℝ) (j : ℕ) :
    finiteSeries g (4^j*R) j = g j (4^j*R) + ∑' n : ℕ, g (n+j) (4^(n+j)*R) := by
  simp only [finiteSeries,pow_add,mul_assoc]

theorem tendsto_finiteSeries (hc : Summable (fun n : ℕ => g n (4^n*R))) :
    Tendsto (fun j : ℕ => finiteSeries g (4^j*R) j) atTop (𝓝 0) := by
  simpa only [finiteSeries_shift,zero_add] using
    hc.tendsto_atTop_zero.add (tendsto_sum_nat_add (fun n : ℕ => g n (4^n*R)))

theorem tendsto_finiteCost (hR : 0 < R) (hc : Summable (fun n : ℕ => g n (4^n*R))) (L : ℝ) :
    Tendsto (fun j : ℕ => (1+2*L/((1/2)^j*(4^j*R))) * finiteSeries g (4^j*R) j)
      atTop (𝓝 0) := by
  have he (j : ℕ) : 2*L/((1/2)^j*(4^j*R)) = (1/2)^j * (2*L/R) := by
    rw [← mul_assoc ((1/2:ℝ)^j),← mul_pow,show (1/2:ℝ)*4 = 2 by norm_num,one_div,inv_pow]
    field_simp
  have hz := tendsto_pow_atTop_nhds_zero_of_lt_one (show 0 ≤ (1/2:ℝ) by norm_num)
    (show (1/2:ℝ) < 1 by norm_num)
  simpa only [he,mul_zero] using
    ((hz.mul_const (2*L/R)).const_add 1).mul (tendsto_finiteSeries hc)

theorem thinRange_of_finiteOrbit (hR : 0 < R)
    (hc : Summable (fun n : ℕ => g n (4^n*R)))
    (hb : ∀ j : ℕ, FiniteBoundAt Ω M g (4^j*R) j) :
    ThinRange Ω M := by
  refine ⟨R,hR,?_⟩
  intro L m hm hl
  exact ⟨_,tendsto_finiteCost hR hc L,fun j _ => hb j hm hl⟩

theorem thinRange_of_finite
    (hb : ∀ᵐ R ∂volume.restrict (Ioi (0:ℝ)), Summable (fun n : ℕ => g n (4^n*R)) ∧
      ∀ j : ℕ, FiniteBoundAt Ω M g (4^j*R) j) :
    ThinRange Ω M := by
  have hv := isOpen_Ioi.measure_pos (μ := volume) (nonempty_Ioi : (Ioi (0:ℝ)).Nonempty)
  have : NeZero (volume.restrict (Ioi (0:ℝ))) := ⟨mt Measure.restrict_eq_zero.mp hv.ne'⟩
  obtain ⟨R,hR,hc,ha⟩ := ((ae_restrict_mem measurableSet_Ioi).and hb).exists
  exact thinRange_of_finiteOrbit hR hc ha

end UniqueCFT.Entropy.Isolated
end
