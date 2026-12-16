module

public import UniqueCFT.Entropy.Repair.CapCost
public import UniqueCFT.Entropy.Repair.Opposite

/-! The inner contact is compared to the common two-shoulder region,
whereas the outer contact is compared directly to the same-sign
start of the repair. Both errors are paid by half the opening times
an unweighted pressure difference. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Repair

open Geometry Geometry.FourArc Sweep Real Set MeasureTheory

variable {S : Finset Site → ℝ} {M N R r a β : ℝ}

def upperLoss (S : Finset Site → ℝ) (N R r β : ℝ) : ℝ :=
  (R+r) * (β/2 * angleAverage (fun ψ => mismatch S (upperSide N R r ψ)
    (Shoulder.joint (N*r) β (N*R) β) N r β))

def startSide (A : Set ℂ) (N R r a : ℝ) :=
  localSide A N (p₀ R r a) (angle (n₀ a)) r 1

def lowerLoss (S : Finset Site → ℝ) (A : Set ℂ) (N R r a β : ℝ) : ℝ :=
  (R+r) * (β/2 * angleAverage (fun ψ => mismatch S (lowerSide N R r ψ)
    (startSide A N R r a) N r β))

private theorem sector {ψ : ℝ} (hψ : ψ ∈ Icc (3*angleWidth) (4*angleWidth)) :
    ψ ∈ Icc 0 (π/2) := by
  unfold angleWidth at hψ
  exact ⟨by linarith [hψ.1,pi_pos], by linarith [hψ.2]⟩

theorem upper_bound (h : StripEntropy S M) (hf : Sweep.Inner.FlipInvariant S)
    (he : ExteriorDecay S) (hn : 0 < N) (hR : 0 < R) (hr : 0 < r) (hg : r ≤ 2*R)
    (hb : 0 < β) (hp : β < π) :
    let q := Shoulder.measured h hn hr hg hb.le hp.le
    let c := Shoulder.pair h hf hn hR hr hb hp
    |(q.R + q.r) * angleAverage (fun ψ => q.upper ψ - c.pos.reference)| ≤
      upperLoss S N R r β := by
  have hc : CapSide S N R r β (upperSide N R r) id :=
    fun _ hψ _ hφ => upper_side h hf he hn hr hg (sector hψ) hp hφ
  have hu := hc.bound h.site hb.le hr.le (Shoulder.joint_measurableSet (N*r) β (N*R) β)
    measurable_id (measurable_upperSide _ _ _)
  rw [reading_joint _ _ _ _ hb.le] at hu
  have ht (ψ : ℝ) : (Shoulder.measured h hn hr hg hb.le hp.le).upper ψ =
      ∫ φ in Ioc (0 : ℝ) (β/2), ArcLoop.capSample S N R r id ψ φ := by
    change (∫ φ in (0 : ℝ)..(β/2), ArcLoop.capSample S N R r id ψ φ) = _
    rw [intervalIntegral.integral_of_le (half_pos hb).le]
  have hv : (Shoulder.pair h hf hn hR hr hb hp).pos.reference = Shoulder.moment S N r R β sin :=
    baseline_sine h hf R hn hr hb hp _
  simp only [ht, hv, abs_mul]
  rw [abs_of_pos (show 0 < (Shoulder.measured h hn hr hg hb.le hp.le).R +
    (Shoulder.measured h hn hr hg hb.le hp.le).r from add_pos hR hr)]
  exact mul_le_mul_of_nonneg_left hu (add_pos hR hr).le

theorem lower_bound (h : StripEntropy S M) (hf : Sweep.Inner.FlipInvariant S)
    (he : ExteriorDecay S) (g : CapGraph) (hn : 0 < N)
    (hR : 0 < R) (hr : 0 < r) (hg : r ≤ 2*R) (hb : 0 < β) (hp : β < π) (a : ℝ) :
    |((field h.site g N).sample hR hr a β).reduced.lower -
      (Shoulder.measured h hn hr hg hb.le hp.le).read.lower| ≤ lowerLoss S g.body N R r a β := by
  have hc : CapSide S N R r β (lowerSide N R r) (fun φ => π-φ) :=
    fun _ hψ _ hφ => lower_side h hf he hn hr hg (sector hψ) hp hφ
  have hm : MeasurableSet (startSide g.body N R r a) :=
    measurable_side g.measurable_body _ _ _ _ _
  have hl := hc.bound h.site hb.le hr.le hm (measurable_const.sub measurable_id')
    (measurable_lowerSide _ _ _)
  let q := Shoulder.measured h hn hr hg hb.le hp.le
  let v := ((field h.site g N).wing (p₀ R r a) (angle (n₀ a)) r 1 β).sine
  have hv : v = reading S (startSide g.body N R r a) N r β sin := by
    have heq := reading_side h hf he g (p₀ R r a) (angle (n₀ a)) hn hr.ne' (Or.inr rfl)
      hb.le hp sin
    rw [abs_of_pos hr] at heq
    exact heq
  have ht (ψ : ℝ) : q.lower ψ =
      ∫ φ in Ioc (0 : ℝ) (β/2), ArcLoop.capSample S N R r (fun φ => π-φ) ψ φ := by
    change (∫ φ in (0 : ℝ)..(β/2), ArcLoop.capSample S N R r (fun φ => π-φ) ψ φ) = _
    rw [intervalIntegral.integral_of_le (half_pos hb).le]
  change |(R+r)*v - (R+r)*angleAverage q.lower| ≤ _
  rw [abs_sub_comm, ← mul_sub, abs_mul, abs_of_pos (add_pos hR hr),
    ← angleAverage_sub_const _ _ q.int_lower, hv]
  simp_rw [ht]
  exact mul_le_mul_of_nonneg_left hl (add_pos hR hr).le

end UniqueCFT.Entropy.Repair
end
