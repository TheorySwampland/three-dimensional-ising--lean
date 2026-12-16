module

public import UniqueCFT.Observation.Collision.Box
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Collision estimate from conditioned local terms

The input on an active slice is a bounded spin observable reproducing
or dominating the piece there. Its size is specified before integrating
any positions. Label reordering, hole exclusion, witness windows, removed
volume, cancellation, and the uniform dyadic sum are derived here.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Observation.Collision

open MeasureTheory Overlap
open scoped Classical

variable {B Ω X : Type*} [MeasurableSpace B] [Fintype Ω] [PseudoMetricSpace X]
    [MeasurableSpace X] {n N m : ℕ}

/-- Active configurations of one ordered geometric branch. -/
def Geometry.active (g : Geometry) (ε : ℝ) (l : Fin 4 → Fin n)
    (b : Branch N) (x : Fin n → X) : Prop :=
  Separated ε x ∧ g.legal x (l 0) (l 1) (l 2) (l 3) b

namespace Terms

variable (T : Terms B X n) (g : Geometry) (ε : ℝ) {l : Fin 4 → Fin n} {b : Branch N}

/-- The local probabilistic input. Once the removed labels have been
fixed, the same observable must work for all active remaining positions. -/
def Conditional (p : B → Ω → ℝ) (ξ : Ω → X → ℝ) (H P : ℝ) (N : ℕ) : Prop :=
  ∀ {l : Fin 4 → Fin n} {b : Branch N} {m : ℕ} (o : b.Ordering l m)
    (y : Fin b.removed → X), (∃ x, g.active ε l b (assemble o.e y x)) →
    ∃ A : B → Ω → ℝ, (∀ i, Measurable (fun z => A z i)) ∧
      (∀ z i, |A z i| ≤ H * P * g.s.amplitude b) ∧
      ∀ z x, g.active ε l b (assemble o.e y x) →
        T.contribution g ε (l, b) (z, assemble o.e y x) ≤
          |weightedMoment (p z) (A z) ξ x|

omit [MeasurableSpace B] [MeasurableSpace X] in
theorem zero_of_inactive {z : B × (Fin n → X)} (h : ¬ g.active ε l b z.2) :
    T.contribution g ε (l, b) z = 0 := by
  by_cases hsep : Separated ε z.2
  · exact T.contribution_of_illegal g ε z (fun hl => h ⟨hsep, hl⟩)
  · simp [contribution, hsep]

omit [MeasurableSpace B] [MeasurableSpace X] in
theorem contribution_nonneg (u : Index n N) (z : B × (Fin n → X)) :
    0 ≤ T.contribution g ε u z := by
  unfold contribution
  split
  · exact g.piece_nonneg _ _ _ _ _
  · exact le_rfl

variable {T g ε} [MeasurableSpace Ω] [MeasurableSingletonClass Ω]
    [BorelSpace X] [SecondCountableTopology X] {ρ : Measure B} {μ : Measure X}
    {p : B → Ω → ℝ} {ξ : Ω → X → ℝ} {c K H P Q C : ℝ}

omit [MeasurableSingletonClass Ω] in
theorem Conditional.slice (ht : T.Conditional g ε p ξ H P N) (hH : 0 ≤ H) (hP : 0 ≤ P)
    (hw : g.Windows ρ p ξ μ c K N) (o : b.Ordering l m) (y : Fin b.removed → X) :
    Slice ρ p ξ μ g.s.γ c K (H * P * g.s.amplitude b) (g.s.boxWidth b o.near)
      (fun z => T.contribution g ε (l, b) (z.1, assemble o.e y z.2)) := by
  let W := fun i => g.box b (y b.anchor) (i ∈ o.near)
  have hm (i) : MeasurableSet (W i) := g.measurable_box _ _ _
  have hwin (i) : Window ρ p ξ g.s.γ c K (μ.restrict (W i)) (g.s.boxWidth b o.near i) :=
    hw b (y b.anchor) (i ∈ o.near)
  have hz (z : B) (x : Fin m → X) (hx : x ∉ Set.univ.pi W) :
      T.contribution g ε (l, b) (z, assemble o.e y x) = 0 :=
    T.contribution_of_illegal g ε _ fun hl => hx (g.mem_boxes o hl)
  by_cases h : ∃ x, g.active ε l b (assemble o.e y x)
  · obtain ⟨A, mA, hA, hd⟩ := ht o y h
    refine ⟨A, W, mA, hA, hm, hwin, hz, fun z x _ => ?_⟩
    rw [abs_of_nonneg (T.contribution_nonneg g ε _ _)]
    by_cases hx : g.active ε l b (assemble o.e y x)
    · exact hd z x hx
    · rw [T.zero_of_inactive g ε hx]
      exact abs_nonneg _
  · have ha := mul_nonneg (mul_nonneg hH hP) (g.s.amplitude_pos b).le
    refine ⟨fun _ _ => 0, W, fun _ => measurable_const, fun _ _ => by simpa using ha,
      hm, hwin, hz, fun z x _ => ?_⟩
    have hn : ¬g.active ε l b (assemble o.e y x) := fun hx => h ⟨x, hx⟩
    dsimp only
    rw [T.zero_of_inactive g ε (z := (z, assemble o.e y x)) hn, abs_zero]
    exact abs_nonneg _

variable [IsFiniteMeasure μ]

omit [MeasurableSingletonClass Ω] in
theorem Conditional.localized (ht : T.Conditional g ε p ξ H P N) (hH : 0 ≤ H) (hP : 0 ≤ P)
    (hw : g.Windows ρ p ξ μ c K N) (hv : VolumeBound g.s μ Q) (hC : Q ^ 3 * P ≤ C)
    (u : Index n N) :
    g.s.Localized ρ p ξ μ c K H C u.2 (T.contribution g ε u) := by
  obtain ⟨l, b⟩ := u
  by_cases h : ∃ x : Fin n → X, g.legal x (l 0) (l 1) (l 2) (l 3) b
  · obtain ⟨x, hx⟩ := h
    have hd := Geometry.distinct_of_legal (l := l) hx
    obtain ⟨m, ⟨o⟩⟩ := hd.exists_ordering
    have hQ := hv.one_le
    have hvol := g.s.volumeFactor_pos b
    have hamp := g.s.amplitude_pos b
    refine Or.inr ⟨m, o.e, o.near, g.s.region b, Q ^ 3 * g.s.volumeFactor b,
      H * P * g.s.amplitude b, o.card_near hd, g.s.measurable_region _, by positivity,
      by positivity, Regime.volume_region hv b, ?_, T.contribution_outside g ε o,
      fun y _ => ht.slice hH hP hw o y⟩
    calc
      _ = H * (Q ^ 3 * P) * (g.s.volumeFactor b * g.s.amplitude b) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hH)
        (mul_pos hvol hamp).le
  · exact Or.inl (funext fun z => T.contribution_of_illegal g ε z (fun hz => h ⟨_, hz⟩))

/-- The derivative estimate in the full product measure. There is no
dependence on the cutoff among the constants on the right. -/
theorem Conditional.bound [IsProbabilityMeasure ρ]
    (ht : T.Conditional g ε p ξ H P N) (hr : T.Regular ρ μ) (hcov : g.s.Covers ε N)
    (hk : ∀ z i j, g.isolated z.2 i j → T.K z i j = -T.K z j i)
    (mp : ∀ t, Measurable (fun x => p x t)) (hp : ∀ x t, 0 ≤ p x t)
    (hp1 : ∀ x, ∑ t, p x t = 1) (hc : 0 < c) (hK : 1 ≤ K)
    (hH : 0 ≤ H) (hP : 0 ≤ P) (hC : 1 ≤ C)
    (hL : labelConstant K c ≤ C) (hQ : Q ^ 3 * P ≤ C)
    (hw : g.Windows ρ p ξ μ c K N) (hv : VolumeBound g.s μ Q) :
    lpNorm (T.derivative ε) 2 (ρ.prod (locations μ n)) ≤
      H * g.s.constant C ^ n * Real.sqrt (n.factorial : ℝ) * g.s.target n :=
  T.derivative_bound g ε hr hcov hk mp hp hp1 hc hK hH hC hL
    (ht.localized hH hP hw hv hQ)

end Terms
end UniqueCFT.Observation.Collision
end
