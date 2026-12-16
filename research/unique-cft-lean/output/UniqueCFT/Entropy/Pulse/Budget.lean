module

public import UniqueCFT.Entropy.Pulse.CappedTransfer
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# The pulse budget from the two measured costs

The long-block guard compares an upper payment for reaching the bent
pair with a lower payment for reaching the flat pair. Both are measured
from one smaller pair, chosen separately for each block length. After
normalization the finite extension bounds and the coarse comparison
supply a table on the original spacetime net.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Pulse

open Geometry.Wedge Geometry.Pulse PulseWord PulseWord.Algebra Filter Sweep
open scoped ENNReal Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {N : Net H} {R h τ k b : ℝ} {s : Speed R h τ k}
    {P : ∀ L : ℝ, Rails (2*R) L → Prop}

namespace Normalization

variable (d : Normalization Ω s P)

/-- The allowed overheads may be sublinear, with different limits for
the bent and flat comparisons. -/
def Payment (n : ℕ) (bent flat : ℝ) : Prop :=
  let p := Path.pulses (longBlock n)
  let i := d.reference (duration_nonneg s.step.le p)
  let j := d.profile (Path.straight_pulses (pure_longBlock n))
  ∃ z, z ≤ i ∧ z ≤ j ∧ (d.family _).cost z j ≤ bent ∧ flat ≤ (d.family _).cost z i

theorem payment_le (v : Vacuum Ω) {n : ℕ} {upper lower : ℝ} (p : d.Payment n upper lower) :
    d.signed (Path.pulses (longBlock n)) ≤ upper - lower := by
  obtain ⟨z,hi,hj,hu,hl⟩ := p
  rw [signed,dite_eq_left (Path.straight_pulses (pure_longBlock n)),
    RailFamily.signed_eq _ v hi hj]
  exact sub_le_sub hu hl

theorem guard (v : Vacuum Ω) {C : ℝ} (hc : Path.LinearCap d.signed C)
    {upper lower : ℕ → ℝ} {u l : ℝ}
    (hu : Tendsto (fun n : ℕ => upper n / (4*n*h)) atTop (𝓝 u))
    (hl : Tendsto (fun n : ℕ => lower n / (4*n*h)) atTop (𝓝 l))
    (he : ∀ᶠ n in atTop, d.Payment n (upper n) (lower n)) :
    limsup (Path.capRate d.signed h) atTop ≤ u-l := by
  have hn : Path.LinearCap (fun w => -d.signed w) C :=
    ⟨hc.nonneg, fun w hw => by rw [abs_neg]; exact hc.bound w hw⟩
  obtain ⟨a,ha⟩ := hn.rate_bounded s.step
  have hlow : ∀ᶠ n in atTop, -a ≤ Path.capRate d.signed h n := by
    change ∀ᶠ n in atTop, Path.capRate (fun w => -d.signed w) h n ≤ a at ha
    filter_upwards [ha] with n h₁
    rw [Path.capRate, neg_div] at h₁
    exact neg_le.mp h₁
  have hh : ∀ᶠ n in atTop, Path.capRate d.signed h n ≤
      upper n / (4*n*h) - lower n / (4*n*h) := by
    filter_upwards [he] with n h₁
    rw [Path.capRate, ← sub_div]
    have hp := s.step
    exact div_le_div_of_nonneg_right (d.payment_le v h₁) (by positivity)
  exact (limsup_le_limsup hh (isCoboundedUnder_le_of_eventually_le atTop hlow)
    (hu.sub hl).isBoundedUnder_le).trans_eq (hu.sub hl).limsup_eq

end Normalization

variable [TopologicalSpace.SeparableSpace H] {u : Frames N Ω h τ k}
    {c : DiskSeam u R} {V : RailMotion N Ω R} {d : RailSchedule N Ω R} {v : Vacuum Ω}

def Extension (N : Net H) (Ω : H) (R h τ k : ℝ) : Prop :=
  ∃ K : ℝ, 0 ≤ K ∧ ∀ p i, full N Ω R h τ k p [i] ≤ ENNReal.ofReal (K * (1 + p.length : ℝ))

omit [TopologicalSpace.SeparableSpace H] in
theorem Extension.finite (e : Extension N Ω R h τ k) (c : DiskSeam u R) (v : Vacuum Ω) :
    ∀ p q, full N Ω R h τ k p q ≠ ⊤ := by
  obtain ⟨_,_,he⟩ := e
  exact (c.cuts.realizes v).finite_of_singleton (v.chain.cut_chain v.symmetric)
    (fun p i => ne_top_of_le_ne_top ENNReal.ofReal_ne_top (he p i))

def Synchronized.costs (x : Synchronized c V s d v)
    (hr : (spatialGain Ω).Represents Ω) (hg : Gluing N R h τ k) (hd : TubeDuality N s)
    (he : Extension N Ω R h τ k)
    (hc : ∃ C, Path.LinearCap (d.scale v s).signed C)
    (hu : limsup (Path.capRate (d.scale v s).signed h) atTop ≤ b) :
    Costs N Ω R h τ k b where
  signed := (d.scale v s).signed
  openings := by
    have hf := he.finite c v
    intro p q hp
    exact Insertions.openings (x.insertions hr hg hf hd) c.cuts v hf hp
  extend := he
  coarse := hc
  flat_zero := (d.scale v s).flat_zero
  guard := hu

def Synchronized.table (x : Synchronized c V s d v)
    (hr : (spatialGain Ω).Represents Ω) (hg : Gluing N R h τ k) (hd : TubeDuality N s)
    (he : Extension N Ω R h τ k)
    (hc : ∃ C, Path.LinearCap (d.scale v s).signed C)
    (hu : limsup (Path.capRate (d.scale v s).signed h) atTop ≤ b) :
    Path.Table Ω (netContact Ω (planeNet N) R) h b :=
  (x.costs hr hg hd he hc hu).table s.step (c.cuts.realizes v)

end UniqueCFT.Entropy.Pulse
end
