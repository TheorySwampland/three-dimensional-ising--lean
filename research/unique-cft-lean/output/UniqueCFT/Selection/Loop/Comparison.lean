module

public import UniqueCFT.Selection.Loop.Experiment

/-! Reduction of endpoint comparison to limits on the actual measured
windows. No measured quantities, test averages, or exact torque laws
need to be supplied as witnesses. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.AngularProbe

open Filter MeasureTheory UniqueCFT.Geometry Entropy.Sweep
open scoped Topology

variable {Ω X : Type*} [MeasurableSpace Ω] [MetricSpace X]
    {P : AngularProfile} {S : Finset Site → ℝ} {M : ℝ}

/-- Local estimates at a single endpoint, with the two openings
chosen before taking the late-time limit. -/
structure LocalLimit (Q : AngularProbe P Ω) (h : LoopData P S M) (t : ℕ → ℝ) : Prop where
  contact : Q.ContactLimit h t
  repairs : ∃ a b : RepairAperture P, (∀ i, b.angle i = 2 * a.angle i) ∧
    Q.RepairLimit h a t ∧ Q.RepairLimit h b t

variable {Q : AngularProbe P Ω} {h : LoopData P S M} {t : ℕ → ℝ}

theorem LocalLimit.of_multiplier (hc : Q.ContactLimit h t) {c : ℝ} (h₁ : 1 ≤ c)
    (ha : ∀ a : RepairAperture P, a.angle =ᶠ[atTop] (fun i => c * P.scale i) →
      Q.RepairLimit h a t)
    (hb : ∀ b : RepairAperture P, b.angle =ᶠ[atTop] (fun i => 2 * c * P.scale i) →
      Q.RepairLimit h b t) : Q.LocalLimit h t := by
  obtain ⟨a,b,he,hd⟩ := RepairAperture.pair P h₁
  refine ⟨hc, a,b,hd,ha a he,hb b ?_⟩
  filter_upwards [he] with i hi
  rw [hd, hi, mul_assoc]

theorem LocalLimit.realize (hl : Q.localRadii) (ha : Q.LocalLimit h t) :
    ∃ e : LoopExperiment (Sample Ω) iteratedTail (Q.reading t), e.observable = Q.original h t := by
  obtain ⟨_,_,he,hu,hv⟩ := ha.repairs
  exact experiment hl ha.contact hu hv he

variable {T : ℕ → ℕ} {Z : ℕ → MotionPoint → ℝ} {Y : ℝ → X}

/-- Only the original difference J*−P has to be transferred between
two endpoint sequences. Each repair may be chosen locally. -/
theorem comparison_of_limits (hl : Q.localRadii)
    (hc : ∀ (k : ℕ → ℕ) (t : ℕ → ℝ) (x : X), StrictMono k → Q.Endpoint T Z k t →
      Tendsto (Y ∘ t) atTop (𝓝 x) → Q.LocalLimit h t)
    (hd : ∀ (k : ℕ → ℕ) (t u : ℕ → ℝ) (x : X), StrictMono k →
      Q.Endpoint T Z k t → Q.Endpoint T Z k u →
      Tendsto (Y ∘ t) atTop (𝓝 x) → Tendsto (Y ∘ u) atTop (𝓝 x) →
      Tendsto (fun ij => Q.original h t ij - Q.original h u ij) iteratedTail (𝓝 0)) :
    Q.Comparison Y T Z := by
  intro k t u x hk ht hu hx hy
  obtain ⟨e, he⟩ := (hc k t x hk ht hx).realize hl
  obtain ⟨e', he'⟩ := (hc k u x hk hu hy).realize hl
  refine ⟨e,e',?_⟩
  rw [he, he']
  exact hd k t u x hk ht hu hx hy

end UniqueCFT.Selection.AngularProbe
end
