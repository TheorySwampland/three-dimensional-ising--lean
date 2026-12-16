module

public import UniqueCFT.Entropy.WordContact
public import UniqueCFT.Entropy.WordLimit
public import UniqueCFT.Entropy.SweepArm
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Net loss for a family of concrete tube measurements

Only singleton extensions need a finite merger estimate. The full
conditional chain gives finiteness of every cut. The flat half-arm is
obtained from finite contacts, and lower semicontinuity at the fixed
disk is supplied by eventual inclusion of the interior tests.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord

open Filter Topology
open scoped ENNReal
open UniqueCFT.Entropy.PulseWord.Algebra

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {D : VonNeumannAlgebra H}

theorem Algebra.Vacuum.of_sequence [TopologicalSpace.SeparableSpace H] (hΩ : ‖Ω‖ = 1)
    (hf : FiniteChain Ω) (ht : SequenceTransfer Ω) (hp : Purifies Ω) (hm : Modular Ω) :
    Vacuum Ω := ⟨hΩ, hf, SequenceTransfer.recovery ht hΩ, hp, hm⟩

/-- Finiteness propagates from the one-step extensions along the chain. -/
theorem Cut.Realizes.finite_of_singleton {A α : Type*} {C : Cut A ℝ≥0∞}
    {d : List α → List α → ℝ≥0∞} (h : C.Realizes d) (hc : C.Chain)
    (hf : ∀ p i, d p [i] ≠ ⊤) (p q : List α) : d p q ≠ ⊤ := by
  induction q using List.reverseRecOn with
  | nil => simp [h.nil_right]
  | append_singleton q i ih =>
    obtain ⟨_, he⟩ := h.cuts p q [i]
    have hn : d p (q ++ [i]) + d q [i] ≠ ⊤ := by
      rw [he.chain hc]
      exact ENNReal.add_ne_top.mpr ⟨ih, hf _ _⟩
    exact (ENNReal.add_ne_top.mp hn).1

namespace Path

variable {c : ℝ → ℝ → ℝ} {g h b t : ℝ} {s : Contact Ω D}

/-- All physical input on one fixed pulse schedule. The step size and
cap bound are held fixed while the period count grows. -/
structure Table (Ω : H) (c : ℝ → ℝ → ℝ) (h b : ℝ) where
  full : Path → Path → ℝ≥0∞
  signed : Path → ℝ
  cuts : (spatialGain Ω).cut.Realizes full
  openings : Openings (spatialGain Ω) (fun p q => (full p q).toReal) signed
  extend : ∃ K : ℝ, 0 ≤ K ∧ ∀ p i,
    full p [i] ≤ ENNReal.ofReal (K * (1 + p.length : ℝ))
  coarse : ∃ C, LinearCap signed C
  flat_zero : ∀ m, signed (flats m) = 0
  straight : ∀ m : ℕ, (full [.flat] (flats m)).toReal = c (4*h) (4*m*h)
  guard : limsup (capRate signed h) atTop ≤ b

def Table.loss (T : Table Ω c h b) (p q : Path) : ℝ := (T.full p q).toReal

theorem Table.flat (T : Table Ω c h b) (hd : Sweep.ArmLaw c g) (hh : 0 < h) :
    FlatRule T.loss T.signed h (Sweep.armLimit c) where
  cap := T.flat_zero
  cut m := by
    rw [Table.loss, T.straight, hd.defect (by positivity) (by positivity)]
    rw [show 4*h + 4*m*h = 4*(m+1 : ℝ)*h by ring]
  nonneg m := hd.limit_nonneg (by positivity)

theorem Table.finite (T : Table Ω c h b) (v : Vacuum Ω) : ∀ p q, T.full p q ≠ ⊤ := by
  obtain ⟨_, _, he⟩ := T.extend
  exact T.cuts.finite_of_singleton (v.chain.cut_chain v.symmetric)
    (fun p i => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (he p i))

theorem Table.fixed (T : Table Ω c h b) (v : Vacuum Ω) (hd : Sweep.ArmLaw c g)
    (hh : 0 < h) : Fixed T.loss T.signed (Sweep.armLimit c) h b := by
  obtain ⟨K, hk, he⟩ := T.extend
  obtain ⟨C, hi⟩ := T.coarse
  apply Fixed.of_openings v.chain v.symmetric v.dual T.cuts (T.finite v) rfl T.openings
    hk _ hi (T.flat hd hh) hh T.guard
  intro p i
  exact (ENNReal.toReal_mono ENNReal.ofReal_ne_top (he p i)).trans_eq
    (ENNReal.toReal_ofReal (by positivity))

/-- Refining a pulse schedule at one fixed mean speed. The terminal arms
and all the moving arms are viewed in the rest frame of the common disk. -/
structure Refinement (c : ℝ → ℝ → ℝ) (s : Contact Ω D) (t b : ℝ) where
  step : ℕ → ℝ
  count : ℕ → ℕ
  cap : ℕ → ℝ
  error : ℕ → ℝ
  k : ℝ
  positive : 0 < k
  small : Tendsto step atTop (𝓝[>] 0)
  many : ∀ᶠ n in atTop, 0 < count n
  length : Tendsto (fun n => count n * step n) atTop (𝓝 t)
  cap_limit : Tendsto cap atTop (𝓝 b)
  negligible : Tendsto (fun n => error n / step n) atTop (𝓝 0)
  table : ∀ n, Table Ω c (step n) (cap n)
  short : ∀ᶠ n in atTop, Short (table n).loss (table n).signed (Sweep.armLimit c)
    (k * step n) (error n)
  reflect : ∀ᶠ n in atTop, arm (table n).loss true (count n) = arm (table n).loss false (count n)
  moving : ℕ → Contact Ω D
  measured : ∀ᶠ n in atTop, (moving n).amount = arm (table n).loss true (count n)
  inside : s.Inside moving

def Refinement.limit (p : Refinement c s t b) (v : Vacuum Ω) (hd : Sweep.ArmLaw c g) :
    PulseLimit (Sweep.armLimit c) t b s.amount where
  step := p.step
  count := p.count
  D n := (p.table n).loss
  Z n := (p.table n).signed
  error := p.error
  cap := p.cap
  k := p.k
  positive := p.positive
  small := p.small
  many := p.many
  length := p.length
  cap_limit := p.cap_limit
  negligible := p.negligible
  fixed := (tendsto_nhdsWithin_iff.mp p.small).2.mono fun n h => (p.table n).fixed v hd h
  short := p.short
  reflect := p.reflect
  interior a ha := by
    filter_upwards [p.measured, p.inside.lower v.unit v.recovery.single ha] with n e h
    exact h.trans_eq e

/-- The full strip-rate deduction with unnormalized conditional losses on
the numerator. The order of the limits is encoded in `Refinement`. -/
theorem contact_net (v : Vacuum Ω) (hd : Sweep.ArmLaw c g) (ht : 0 < t)
    {i : ℝ} {δ : ℕ → ℝ} (he : Tendsto δ atTop (𝓝 0))
    {L : ℕ → Contact Ω D} (hp : ∀ᶠ n in atTop, Nonempty (Refinement c (L n) t (-i + δ n))) :
    0 ≤ limsup (fun n => (L n).amount / (2*t)) atTop ∧
    limsup (fun n => (L n).amount / (2*t)) atTop ≤ Sweep.armSlope c - i ∧
    Sweep.armSlope c - i ≤ g - i :=
  net_bound ht hd.tendsto_slope hd.slope_bound he
    (Eventually.of_forall (fun n => (L n).nonneg))
    (hp.mono (fun _ h => h.map fun p => p.limit v hd))

end Path
end UniqueCFT.Entropy.PulseWord
end
