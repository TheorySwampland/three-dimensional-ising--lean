module

public import UniqueCFT.Entropy.Pulse.Terminal
public import UniqueCFT.Entropy.Contact.Refinement

/-! A row of physical pulse tables gives a row of actual contacts in
the fixed disk frame. The only net approximation used is on bounded
open regions. In particular there is no assumed finiteness, recovery
or continuity for the terminal contact itself. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Filter Sweep Schedule
open scoped Topology ENNReal

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {N : Net H} {Ω : H} {R L z g : ℝ} {c : ℝ → ℝ → ℝ}

/-- The cap error goes to zero across speeds. The step error in each
individual schedule goes to zero before that limit. -/
structure Row (N : Net H) (Ω : H) (c : ℝ → ℝ → ℝ) (R L z : ℝ) where
  positive : 0 < L
  τ : ℕ → ℝ
  k : ℕ → ℝ
  lower : ∀ n, 0 ≤ τ n
  upper : ∀ n, τ n ≤ 1 / 2
  error : ℕ → ℝ
  negligible : Tendsto error atTop (𝓝 0)
  schedule : ∀ n, Schedule Ω c L (-z + error n)
  reads : ∀ n, (schedule n).Reads N R (τ n) (k n)

namespace Row

variable (r : Row N Ω c R L z) (v : Vacuum Ω) (hl : Local N.alg) (hJ : Reflection N Ω)

/-- Explicit construction with chosen interior factors and terminal
finiteness, when these are already available from the physical model. -/
def pulseRowOfTests
    (a : ∀ n i, CompactTests N (constantArm R L (mean (r.τ n) (r.k n)) i))
    (hf : ∀ n, terminal N Ω R L (r.τ n) (r.k n) ≠ ⊤) :
    PulseRow Ω (N.alg (disk R)) c z where
  length := L
  positive := r.positive
  cost n := contact hl (hf n)
  error := r.error
  negligible := r.negligible
  refine := Eventually.of_forall fun n => (r.reads n).refinement v hl hJ
    (r.lower n) (r.upper n) (a n) (hf n)

variable [TopologicalSpace.SeparableSpace H]
    (hm : ∀ U : Set Point, IsOpen U → Bornology.IsBounded U → Approximable (N.alg U))
    (hd : ArmLaw c g)

/-- The straight-arm law suffices to construct the actual contacts
without a separate bound for the terminal two-arm measurements. -/
def pulseRow : PulseRow Ω (N.alg (disk R)) c z :=
  r.pulseRowOfTests v hl hJ
    (fun n => constantTests hm R L (mean (r.τ n) (r.k n)))
    (fun n => (r.reads n).finite v hl hJ (r.lower n) (r.upper n)
      (constantTests hm R L (mean (r.τ n) (r.k n))) hd r.positive)

include v hl hJ hm hd in
theorem vanishing (he : armSlope c = z) :
    Tendsto (fun n => (terminal N Ω R L (r.τ n) (r.k n)).toReal) atTop (𝓝 0) :=
  (r.pulseRow v hl hJ hm hd).vanishing v hd he

end Row

variable [TopologicalSpace.SeparableSpace H]

/-- A single cofinal sequence of speed parameters is enough. -/
theorem pulseRow_of_eventually (v : Vacuum Ω) (hl : Local N.alg) (hJ : Reflection N Ω)
    (hm : ∀ U : Set Point, IsOpen U → Bornology.IsBounded U → Approximable (N.alg U))
    (hd : ArmLaw c g) (hL : 0 < L) {e : ℕ → ℝ} (he : Tendsto e atTop (𝓝 0))
    (hr : ∀ᶠ n in atTop, ∃ τ k : ℝ, 0 ≤ τ ∧ τ ≤ 1/2 ∧
      ∃ p : Schedule Ω c L (-z + e n), p.Reads N R τ k) :
    Nonempty (PulseRow Ω (N.alg (disk R)) c z) := by
  obtain ⟨m,hm'⟩ := eventually_atTop.mp hr
  choose τ k h₀ h₁ p hp using fun n => hm' (n+m) (Nat.le_add_left _ _)
  have ht : Tendsto (fun n : ℕ => n+m) atTop atTop := tendsto_add_atTop_nat m
  let r : Row N Ω c R L z := ⟨hL, τ, k, h₀, h₁, fun n => e (n+m),
    he.comp ht, p, hp⟩
  exact ⟨r.pulseRow v hl hJ hm hd⟩

end UniqueCFT.Entropy.Pulse
end
