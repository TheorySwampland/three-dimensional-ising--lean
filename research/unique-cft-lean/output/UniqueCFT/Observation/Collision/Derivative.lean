module

public import UniqueCFT.Observation.Collision.Measurable
public import UniqueCFT.Observation.Collision.Localization
import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
import Mathlib.MeasureTheory.Function.LpSeminorm.SMul

/-!
# Transport derivative on a separated configuration set

Only the individual derivatives and counterterms need square integrability
on a fixed mesh. The uniform estimate comes from conditioning each of the
explicit geometric pieces and is independent of the number of levels.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision

open MeasureTheory
open scoped Classical

/-- One scalar velocity component, the corresponding label differences,
and the pair counterterms multiplied by the moments of the other labels. -/
structure Terms (B X : Type*) (n : ℕ) where
  v : X → ℝ
  D : B × (Fin n → X) → Fin n → ℝ
  K : B × (Fin n → X) → Fin n → Fin n → ℝ

variable {B X : Type*} {n N : ℕ} [PseudoMetricSpace X]

namespace Terms

variable (T : Terms B X n) (g : Geometry) (ε : ℝ)

/-- Derivative sum on the separated part of configuration space. -/
def derivative (z : B × (Fin n → X)) : ℝ :=
  if Separated ε z.2 then ∑ i, T.v (z.2 i) * T.D z i else 0

/-- A nonnegative localized majorant on a single branch. -/
def contribution (u : Index n N) (z : B × (Fin n → X)) : ℝ :=
  if Separated ε z.2 then g.piece z.2 (T.v ∘ z.2) (T.D z) (T.K z) u else 0

/-- Pointwise comparison after the cancellation. -/
theorem derivative_le (hc : g.s.Covers ε N)
    (hk : ∀ z i j, g.isolated z.2 i j → T.K z i j = -T.K z j i)
    (z : B × (Fin n → X)) :
    ‖T.derivative ε z‖ ≤ ∑ u : Index n N, T.contribution g ε u z := by
  by_cases h : Separated ε z.2
  · simp only [derivative, contribution, ite_eq_left h, Real.norm_eq_abs]
    exact g.derivative_le_pieces z.2 (T.v ∘ z.2) (T.D z) (T.K z) hc h (hk z)
  · simp [derivative, contribution, h]

variable [MeasurableSpace B] [MeasurableSpace X]

/-- Mesh-dependent integrability, with no uniform constant required. -/
structure Regular (ρ : Measure B) (μ : Measure X) : Prop where
  derivative : ∀ i, MemLp (fun z => T.v (z.2 i) * T.D z i) 2 (ρ.prod (locations μ n))
  pair : ∀ i j k, MemLp (fun z => T.v (z.2 k) * T.K z i j) 2 (ρ.prod (locations μ n))

variable {T} {ρ : Measure B} {μ : Measure X} [BorelSpace X] [SecondCountableTopology X]

private theorem Regular.subtract (hr : T.Regular ρ μ) (i j k : Fin n) :
    MemLp (fun z => T.v (z.2 k) * g.subtract z.2 (T.K z) i j)
      2 (ρ.prod (locations μ n)) := by
  have hs : MeasurableSet {z : B × (Fin n → X) | g.isolated z.2 i j} :=
    measurable_snd (g.measurable_isolated i j)
  convert ((hr.pair i j k).indicator hs.nullMeasurableSet) using 1
  funext z
  simp [Set.indicator, Geometry.subtract, mul_ite]

private theorem Regular.magnitude (hr : T.Regular ρ μ) (i : Fin n ⊕ (Fin n × Fin n)) :
    MemLp (fun z => g.magnitude z.2 (T.v ∘ z.2) (T.D z) (T.K z) i)
      2 (ρ.prod (locations μ n)) := by
  cases i with
  | inl i =>
    have h := (hr.derivative i).sub
      (memLp_finsetSum Finset.univ (fun j _ => hr.subtract g i j i))
    simpa only [Geometry.magnitude, Sum.elim_inl, Geometry.residual, Function.comp_apply,
      mul_sub, Finset.mul_sum, Pi.sub_apply, Real.norm_eq_abs] using h.norm
  | inr ij =>
    obtain ⟨i, j⟩ := ij
    have h := ((hr.subtract g i j i).sub (hr.subtract g i j j)).mul_const (2 : ℝ)⁻¹
    simpa only [Geometry.magnitude, Sum.elim_inr, Geometry.flux, Function.comp_apply,
      sub_mul, div_eq_mul_inv, Pi.sub_apply, Real.norm_eq_abs] using h.norm

theorem Regular.contribution (hr : T.Regular ρ μ) (u : Index n N) :
    MemLp (T.contribution g ε u) 2 (ρ.prod (locations μ n)) := by
  have hs : MeasurableSet {z : B × (Fin n → X) | Separated ε z.2} :=
    measurable_snd (measurable_separated ε)
  have ht : MeasurableSet {z : B × (Fin n → X) |
      g.legal z.2 (u.1 0) (u.1 1) (u.1 2) (u.1 3) u.2} :=
    measurable_snd (g.measurable_legal _ _ _ _ _)
  convert (((hr.magnitude g (Index.owner u)).indicator ht.nullMeasurableSet).indicator
    hs.nullMeasurableSet) using 1
  funext z
  simp [Set.indicator, Terms.contribution, Geometry.piece]

theorem Regular.derivative_memLp (hr : T.Regular ρ μ) :
    MemLp (T.derivative ε) 2 (ρ.prod (locations μ n)) := by
  have hs : MeasurableSet {z : B × (Fin n → X) | Separated ε z.2} :=
    measurable_snd (measurable_separated ε)
  convert ((memLp_finsetSum Finset.univ (fun i _ => hr.derivative i)).indicator
    hs.nullMeasurableSet) using 1
  funext z
  simp [Set.indicator, Terms.derivative]

variable {Ω : Type*} [Fintype Ω] [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [IsProbabilityMeasure ρ] [IsFiniteMeasure μ] {p : B → Ω → ℝ}
    {ξ : Ω → X → ℝ} {c K H C : ℝ}

/-- Collision estimate for the actual derivative sum, from local spin
conditioning on each of its seven explicitly supported pieces. -/
theorem derivative_bound (hr : T.Regular ρ μ) (hcov : g.s.Covers ε N)
    (hk : ∀ z i j, g.isolated z.2 i j → T.K z i j = -T.K z j i)
    (mp : ∀ t, Measurable (fun x => p x t)) (hp : ∀ x t, 0 ≤ p x t)
    (hp1 : ∀ x, ∑ t, p x t = 1) (hc : 0 < c) (hK : 1 ≤ K)
    (hH : 0 ≤ H) (hC : 1 ≤ C) (hL : labelConstant K c ≤ C)
    (hl : ∀ u : Index n N,
      g.s.Localized ρ p ξ μ c K H C u.2 (T.contribution g ε u)) :
    lpNorm (T.derivative ε) 2 (ρ.prod (locations μ n)) ≤
      H * g.s.constant C ^ n * Real.sqrt (n.factorial : ℝ) * g.s.target n := by
  obtain ⟨hi, hb⟩ := g.s.derivative_bound_of_slices mp hp hp1 hc hK hH hC hL
    rfl (hr.contribution g ε) hl
  refine (lpNorm_mono_real hi ?_).trans hb
  intro z
  rw [Finset.sum_apply]
  exact T.derivative_le g ε hcov hk z

end Terms
end UniqueCFT.Observation.Collision
end
