module

public import UniqueCFT.Lattice.Report.Radial.Derivative
public import UniqueCFT.Lattice.Report.Radial.Limit
public import UniqueCFT.Lattice.Report.Projection.Bracket
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Lift all rooted ratio derivatives to the weighted Banach space.
Use a slightly larger admissible weight to bound the derivative
of each coordinate geometrically, uniformly in a real neighborhood. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Report.Lift

open Filter QFTModel.Ising3D Radial Projection
open scoped Classical Topology

variable {ν : CriticalState} {p : NormalizationTest} {P : Protocol ν p}
    {w : Weight} {a : P.menu.A} {r C : ℝ} {v : ℝ → Space P.menu.A}
    {f : ℝ → (Site → P.menu.A) → ℝ}

private theorem exists_weight (hw : w.value^2*r < 1) :
    ∃ b : Weight, w.value < b.value ∧ b.value^2*r < 1 := by
  have h₁ : Tendsto (fun t : ℝ => t * (3/4)) (𝓝[>] w.value) (𝓝 (w.value * (3/4))) :=
    (tendsto_id.mono_left nhdsWithin_le_nhds).mul_const _
  have h₂ : Tendsto (fun t : ℝ => t^2*r) (𝓝[>] w.value) (𝓝 (w.value^2*r)) :=
    ((tendsto_id.mono_left nhdsWithin_le_nhds).pow 2).mul_const _
  obtain ⟨t,ht,hb,hc⟩ := ((show ∀ᶠ t in 𝓝[>] w.value, w.value < t from self_mem_nhdsWithin).and
    ((h₁.eventually_lt_const w.hi).and (h₂.eventually_lt_const hw))).exists
  exact ⟨⟨t,w.lo.trans ht,hb⟩,ht,hc⟩

private theorem bound_level {A : Type} [Fintype A] (a : A) {g : (Site → A) → ℝ}
    (hg : Decay r C g) {b : Weight} (hw : w.value^2*r < 1) (hb : b.value^2*r < 1)
    (n : ℕ) (y : Table A n) :
    |bracket w a g n y| ≤ cost b r * C * (w.value/b.value)^n := by
  have hu : |levels b a g n y| ≤ cost b r * C :=
    (Real.norm_eq_abs _).symm.trans_le
      ((norm_le_pi_norm (levels b a g n) y).trans (hg.levels_le hb a n))
  have h₁ := b.pos
  have h₂ := w.pos
  have he : bracket w a g n y = levels b a g n y * (w.value/b.value)^n := by
    rw [hg.bracket_apply hw,levels,div_pow]
    field_simp
  rw [he,abs_mul,abs_of_pos (by positivity : 0 < (w.value/b.value)^n)]
  exact mul_le_mul_of_nonneg_right hu (by positivity)

theorem deriv_of_read (hw : w.value^2*r < 1)
    (hm : ∀ᶠ z in 𝓝 (0:ℝ), v z ∈ P.states w a)
    (hf : ∀ᶠ z in 𝓝 (0:ℝ), Decay r C (f z))
    (hd : ∀ᶠ z in 𝓝 (0:ℝ), ∀ x, HasDerivAt (fun t => read w x (v t)) (total a (f z) x) z) :
    HasDerivAt v (bracket w a (f 0)) 0 := by
  obtain ⟨b,hb,hb'⟩ := exists_weight hw
  have hp := (hf.self_of_nhds).pos
  have hc := (hf.self_of_nhds).nonneg
  refine hasDerivAt_of_levels (v := fun z => bracket w a (f z))
    ⟨div_pos w.pos b.pos,(div_lt_one b.pos).mpr hb⟩
    (mul_nonneg (cost_nonneg b hp.le) hc) ?_
  filter_upwards [eventually_eventually_nhds.mpr hm,hf,hd] with z hv hz hder n y
  refine ⟨?_,bound_level a hz hw hb' n y⟩
  rw [hz.bracket_apply hw]
  have hl : HasDerivAt (fun t => layer a (fun x => read w x (v t)) n y)
      (layer a (total a (f z)) n y) z := by
    cases n with
    | zero => exact hder _
    | succ n => exact (hder _).sub (hder _)
  apply (hl.const_mul (w.value^n)).congr_of_eventuallyEq
  filter_upwards [hv] with t ht
  exact layer_read ht n y

end UniqueCFT.Report.Lift
end
