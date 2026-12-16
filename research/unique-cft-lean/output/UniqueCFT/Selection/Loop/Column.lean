module

public import UniqueCFT.Selection.Loop.Comparison
public import UniqueCFT.Entropy.Repair.Column
public import UniqueCFT.Geometry.Collar

/-! Fixed-cutoff endpoint columns. Their sampling and integrability
come from the original lattice loop. Only a whole-interval modulus and
the comparison at a fixed physical angle remain for window removal. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Selection.AngularProbe

open MeasureTheory Set Filter Real UniqueCFT.Geometry Entropy Entropy.Sweep
open scoped Topology

variable {Ω : Type*} [MeasurableSpace Ω] {P : AngularProfile}
    {S : Finset Site → ℝ} {M : ℝ}

def column (Q : AngularProbe P Ω) (h : LoopData P S M) (u : ℝ) : LoopColumn (Sample Ω) ℂ := by
  have := Q.probability
  let t : ℕ → ℝ := fun _ => u
  let ij : ℕ × ℕ := (0,0)
  have hμ : IsProbabilityMeasure (Q.law t ij) := Q.physical.probability u Q.μ
  have hr := Q.radii t ij
  exact Repair.column h.entropy (Observed.const (Q.law t ij) (exp u)) hr.1 hr.2
    (fun _ => exp_pos _) (cap_pos u) (cap_small u)

theorem column_sample (Q : AngularProbe P Ω) (h : LoopData P S M) (t : ℕ → ℝ) (ij : ℕ × ℕ) :
    (Q.column h (t ij.2)).Sample (P.scale ij.1) (Q.original h t ij) := by
  obtain ⟨_,hq⟩ := Q.loop_finite h t ij
  refine ⟨fun z => (Q.loop h t ij z).read.transfer, ⟨hq.transfer.integrable, rfl⟩, ?_⟩
  refine Eventually.of_forall fun z => ⟨Q.cutoff ij z, ⟨?_, (Q.cutoff_bound ij z).2⟩, rfl⟩
  rw [cutoff, div_eq_mul_one_div]
  exact mul_le_mul_of_nonneg_left (le_max_left _ _) (P.admissible ij.1).1.le

/-- Unscaled fixed-angle observation as a function of central log-time. -/
def fixed (Q : AngularProbe P Ω) (h : LoopData P S M) (u b : ℝ) := (Q.column h u).fixed b

def CollarBound (Q : AngularProbe P Ω) (h : LoopData P S M) (t : ℕ → ℝ) : Prop :=
  ∃ e : ℝ → ℝ, Tendsto e (𝓝[>] 0) (𝓝 0) ∧
    ∀ᶠ b in 𝓝[>] (0 : ℝ), ∀ δ ∈ Ioc 0 b, ∀ c > e b, ∀ᶠ j in atTop,
      Q.fixed h (t j) b - Q.fixed h (t j) δ < c

variable {Q : AngularProbe P Ω} {h : LoopData P S M} {t u : ℕ → ℝ}

def CollarBound.collar (hc : Q.CollarBound h t) :
    Collar (Sample Ω) ℂ atTop atTop (Q.original h t) where
  column j := Q.column h (t j)
  angle := P.scale
  error := hc.choose
  small := P.small
  vanishes := hc.choose_spec.1
  interval := hc.choose_spec.2
  measured := Eventually.of_forall (Q.column_sample h t)

theorem original_difference (ht : Q.CollarBound h t) (hu : Q.CollarBound h u)
    (hd : ∀ᶠ b in 𝓝[>] (0 : ℝ),
      Tendsto (fun j => Q.fixed h (t j) b - Q.fixed h (u j) b) atTop (𝓝 0)) :
    Tendsto (fun ij => Q.original h t ij - Q.original h u ij) iteratedTail (𝓝 0) :=
  ht.collar.difference hu.collar hd

theorem comparison_of_fixed {X : Type*} [MetricSpace X] {T : ℕ → ℕ}
    {Z : ℕ → MotionPoint → ℝ} {Y : ℝ → X} (hl : Q.localRadii)
    (hc : ∀ (k : ℕ → ℕ) (t : ℕ → ℝ) (x : X), StrictMono k → Q.Endpoint T Z k t →
      Tendsto (Y ∘ t) atTop (𝓝 x) → Q.LocalLimit h t ∧ Q.CollarBound h t)
    (hd : ∀ (k : ℕ → ℕ) (t u : ℕ → ℝ) (x : X), StrictMono k →
      Q.Endpoint T Z k t → Q.Endpoint T Z k u →
      Tendsto (Y ∘ t) atTop (𝓝 x) → Tendsto (Y ∘ u) atTop (𝓝 x) →
      ∀ᶠ b in 𝓝[>] (0 : ℝ), Tendsto (fun j => Q.fixed h (t j) b - Q.fixed h (u j) b)
        atTop (𝓝 0)) :
    Q.Comparison Y T Z := by
  apply comparison_of_limits hl (h := h)
    (fun k t x hk ht hx => (hc k t x hk ht hx).1)
  intro k t u x hk ht hu hx hy
  exact original_difference (hc k t x hk ht hx).2 (hc k u x hk hu hy).2 (hd k t u x hk ht hu hx hy)

end UniqueCFT.Selection.AngularProbe
end
