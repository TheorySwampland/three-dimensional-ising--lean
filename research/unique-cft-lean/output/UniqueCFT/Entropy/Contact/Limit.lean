module

public import UniqueCFT.Entropy.SweepResult
public import UniqueCFT.Entropy.SweepArm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! The lower limit of contact measurements. The extended-real formulation
keeps arbitrarily large readings until a finite short-arm bound is known. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Set Filter
open scoped Topology ENNReal
variable {S : Finset Site → ℝ} {b r u v x y g : ℝ} {N s : ℕ → ℝ}

/-- Contact of fixed physical arms, in lattice units. -/
def scaledContact (S : Finset Site → ℝ) (N s : ℕ → ℝ) (u v : ℝ) (n : ℕ) : ℝ :=
  contact S (N n*s n) (N n*u) (N n*v)

/-- Extended lower limit along real mesh scales. -/
def contactLimit (S : Finset Site → ℝ) (N s : ℕ → ℝ) (u v : ℝ) : ℝ≥0∞ :=
  liminf (fun n => ENNReal.ofReal (scaledContact S N s u v n)) atTop

theorem ofReal_le_contactLimit
    (h : ∀ y : ℝ, y < x → ∀ᶠ n in atTop, y < scaledContact S N s u v n) :
    ENNReal.ofReal x ≤ contactLimit S N s u v := by
  apply le_of_forall_lt_imp_le_of_dense
  intro z hz
  have hn := ne_top_of_lt hz
  have ht := h z.toReal ((ENNReal.lt_ofReal_iff_toReal_lt hn).mp hz)
  refine le_liminf_of_le (h := ?_)
  filter_upwards [ht] with n h'
  exact (ENNReal.ofReal_toReal hn).symm.trans_le (ENNReal.ofReal_le_ofReal h'.le)

theorem eventually_lt_scaledContact (h : StripEntropy S b)
    (hN : Tendsto N atTop atTop) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hx : ENNReal.ofReal x ≤ contactLimit S N s u v) (hy : y < x) :
    ∀ᶠ n in atTop, y < scaledContact S N s u v n := by
  rcases lt_or_ge y 0 with hy' | hy'
  · filter_upwards [hN.eventually (eventually_ge_atTop 0)] with n hn
    exact hy'.trans_le (contact_nonneg h.submod h.translate _ (mul_nonneg hn hu) (mul_nonneg hn hv))
  have ht := (ENNReal.ofReal_lt_ofReal_iff (hy'.trans_lt hy)).mpr hy
  unfold contactLimit at hx
  filter_upwards [eventually_lt_of_lt_liminf (ht.trans_le hx)] with n hn
  have ha := (ENNReal.lt_ofReal_iff_toReal_lt ENNReal.ofReal_ne_top).mp hn
  rwa [ENNReal.toReal_ofReal hy'] at ha

theorem scaledContact_le (h : StripEntropy S b)
    (hr : 0 < r) (hN : Tendsto N atTop atTop) (hs : Tendsto s atTop (𝓝 r))
    (hu : 0 ≤ u) (hv : 0 ≤ v) :
    ∀ᶠ n in atTop, scaledContact S N s u v n ≤ min u v * (N n * contactRate S (N n*s n)) := by
  filter_upwards [hN.eventually (eventually_gt_atTop 0),hs.eventually_const_lt hr] with n hn hn'
  have ht := (h.straightSweep (mul_pos hn hn')).contact_bounds _ _
    (mul_nonneg hn.le hu) (mul_nonneg hn.le hv)
  rw [← mul_min_of_nonneg _ _ hn.le, mul_comm (N n) (min u v), mul_assoc] at ht
  exact ht.2

theorem contactLimit_le_of_tendsto (h : StripEntropy S b)
    (hr : 0 < r) (hN : Tendsto N atTop atTop) (hs : Tendsto s atTop (𝓝 r))
    (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hg : Tendsto (fun n => N n * contactRate S (N n*s n)) atTop (𝓝 g)) :
    contactLimit S N s u v ≤ ENNReal.ofReal (min u v * g) := by
  rw [← (ENNReal.tendsto_ofReal (hg.const_mul (min u v))).liminf_eq]
  exact liminf_le_liminf ((scaledContact_le h hr hN hs hu hv).mono
    (fun _ hn => ENNReal.ofReal_le_ofReal hn))

/-- Exhaust the second arm only after transferring every finite contact.
No uniformity in its length is required. -/
theorem ArmLaw.eventually_lt_excess {d : ℝ → ℝ → ℝ} (hd : ArmLaw d g) (h : StripEntropy S b)
    (hN : Tendsto N atTop atTop) (s : ℕ → ℝ) (hu : 0 ≤ u)
    (hl : ∀ v, 0 ≤ v → ENNReal.ofReal (d u v) ≤ contactLimit S N s u v)
    (hy : y < armLimit d u) :
    ∀ᶠ n in atTop, y < excess S (N n*s n) (N n*u) := by
  obtain ⟨v,hv,hv'⟩ := ((eventually_ge_atTop (0 : ℝ)).and
    ((hd.tendsto_limit hu).eventually_const_lt hy)).exists
  filter_upwards [hN.eventually (eventually_ge_atTop 0),
    eventually_lt_scaledContact h hN hu hv (hl v hv) hv'] with n hn ht
  exact ht.trans_le (contact_le_excess h.submod h.translate h.nonneg _
    (mul_nonneg hn hu) (mul_nonneg hn hv))

end UniqueCFT.Entropy.Sweep
end
