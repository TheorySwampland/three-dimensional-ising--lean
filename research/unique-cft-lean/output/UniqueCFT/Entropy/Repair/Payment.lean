module

public import UniqueCFT.Entropy.Repair.Pair
public import UniqueCFT.Entropy.Loop.ForceWork

/-! Work of the three physical reference wings. The radius multiplier
is uniformly bounded by six times the active radius throughout the
legal sector, even on the exit wing. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Shoulder

open Geometry Real MeasureTheory Set

variable {S : Finset Site → ℝ} {N s R r D β M : ℝ}

theorem payment_nonneg (h : StripEntropy S M) (hs : 0 < s) (u : ℝ)
    (hb : 0 < β) (hp : β < π) : 0 ≤ payment S s u β := by
  have he := tail_payment h zero_lt_one hs u hb hp
  rw [one_mul, one_mul] at he
  rw [← he]
  exact div_nonneg (wedge h zero_lt_one hs u hb hp).work_nonneg hb.le

theorem reference_cost (h : StripEntropy S M) (hf : Sweep.Inner.FlipInvariant S)
    (hn : 0 < N) (hs : 0 < s) (u : ℝ) (hb : 0 < β) (hp : β < π) (hd : 0 ≤ D) :
    (reference h hf hn hs u hb hp hd).cost =
      (4*D/s) * payment S (N*s) (N*u) β := by
  rw [← tail_payment h hn hs u hb hp]
  change D * (4 * (tail h hn hs u hb hp).work / (s * β)) = _
  ring

theorem reference_cost_le (h : StripEntropy S M) (hf : Sweep.Inner.FlipInvariant S)
    (hn : 0 < N) (hs : 0 < s) (u : ℝ) (hb : 0 < β) (hp : β < π) (hd : 0 ≤ D)
    (hu : D ≤ 6*s) :
    |(reference h hf hn hs u hb hp hd).cost| ≤ 24 * payment S (N*s) (N*u) β := by
  have hv := payment_nonneg h (mul_pos hn hs) (N*u) hb hp
  rw [reference_cost, abs_of_nonneg (by positivity)]
  exact mul_le_mul_of_nonneg_right ((div_le_iff₀ hs).mpr (by linarith only [hu])) hv

theorem pair_cost (h : StripEntropy S M) (hf : Sweep.Inner.FlipInvariant S)
    (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (hg : r ≤ 2*R) (hl : R ≤ 2*r)
    (hb : 0 < β) (hp : β < π) :
    let q := pair h hf hn hR hr hb hp
    |q.pos.cost| ≤ 24 * payment S (N*r) (N*R) β ∧
    |q.neg.cost| ≤ 24 * payment S (N*R) (N*r) β ∧
    |q.exit.cost| ≤ 24 * payment S (N*R) (N*(R+2*r)) β :=
  ⟨reference_cost_le h hf hn hr R hb hp (add_pos hR hr).le (by linarith),
   reference_cost_le h hf hn hR r hb hp (add_pos hR hr).le (by linarith),
   reference_cost_le h hf hn hR (R+2*r) hb hp (mul_pos two_pos (add_pos hR hr)).le
     (by linarith)⟩

variable {Ω : Type*} [MeasurableSpace Ω] {x y z b e : Ω → ℝ}

theorem measurable_reference_cost (h : StripEntropy S M) (hf : Sweep.Inner.FlipInvariant S)
    (hx : Measurable x) (hy : Measurable y) (hz : Measurable z) (hb : Measurable b)
    (hd : Measurable e) (hx' : ∀ w, 0 < x w) (hy' : ∀ w, 0 < y w)
    (hb' : ∀ w, 0 < b w) (hp : ∀ w, b w < π) (hd' : ∀ w, 0 ≤ e w) :
    Measurable (fun w => (reference h hf (hx' w) (hy' w) (z w) (hb' w) (hp w) (hd' w)).cost) := by
  simp_rw [reference_cost]
  exact ((hd.const_mul _).div hy).mul (measurable_payment S (hx.mul hy) (hx.mul hz) hb)

end UniqueCFT.Entropy.Sweep.Shoulder
end
