module

public import StressTensor.Spin.Product.Shell
import UniqueCFT.Lattice.Mirror.Infinite
import UniqueCFT.Lattice.Mixing.Parity
import UniqueCFT.Lattice.Mixing.Ratio
import UniqueCFT.Lattice.Report.Response.Block.Compact
import NonzeroQFT.AtlasUpperCubeGeometry
import Mathlib.Tactic.FieldSimp

/-! A pair tested against an arbitrary exterior reading is projected first
onto two disjoint shells. The two magnetic arms pay for the small-scale
denominator in the even relative mixing estimate. -/

@[expose] public section
noncomputable section
namespace StressTensor.PrimaryShift

open MeasureTheory QFTModel.Ising3D StressTensor.Spin
open UniqueCFT.Mixing UniqueCFT.Report.Response
open UniqueCFT.Transfer (shell mem_shell)
open ConstructiveQFT.Model.Ising3D.ScalingLimit
  (latticeRadius mem_box_iff_latticeRadius_le axialCorrelation)
open IsingI.Harnack (radius_triangle radius_symm)
open IsingI.BoxHit (density)

variable {ν : CriticalState} {x y : Site} {s R : ℕ} {S T U : Finset Site}
    {H F G : SpinConfiguration → ℝ}

/-- An even reading may use the even part of any exact predictor. -/
theorem paired_even (hF : SpinLocal S F) (hG : SpinLocal T G)
    (he : ∀ σ, F (fun i => !(σ i)) = F σ)
    (h : ∀ H, SpinLocal U H →
      (∫ σ, F σ * H σ ∂ν.val.toMeasure) = ∫ σ, G σ * H σ ∂ν.val.toMeasure)
    (hH : SpinLocal U H) :
    (∫ σ, F σ * H σ ∂ν.val.toMeasure) = ∫ σ, evenPart G σ * H σ ∂ν.val.toMeasure := by
  have hev := (hG.product hH.reversal).integral_reversal ν
  simp only [Bool.not_not] at hev
  have hrv := (hF.product hH.reversal).integral_reversal ν
  simp only [he, Bool.not_not] at hrv
  simp only [evenPart, div_mul_eq_mul_div, add_mul]
  rw [integral_div, integral_add ((hG.product hH).integrable ν.val)
    ((hG.reversal.product hH).integrable ν.val), hev, ← h H hH, ← h _ hH.reversal, ← hrv]
  ring

def pairSpin (x y : Site) (σ : SpinConfiguration) : ℝ := spinValue σ x * spinValue σ y

theorem pairSpin_local (x y : Site) : SpinLocal ({x} ∪ {y}) (pairSpin x y) :=
  (spin_local x).product (spin_local y)

def pairShell (ν : CriticalState) (s : ℕ) (x y : Site) (σ : SpinConfiguration) : ℝ :=
  predicted ν s x σ * predicted ν s y σ

theorem pairShell_local (ν : CriticalState) (s : ℕ) (x y : Site) :
    SpinLocal (shell x s ∪ shell y s) (pairShell ν s x y) :=
  (predicted_local ν s x).product (predicted_local ν s y)

theorem pairShell_size {K : ℝ} (h : ∀ (x : Site) (σ : SpinConfiguration),
    |predicted ν s x σ| ≤ K * arm ν s) :
    size ν (evenPart (pairShell ν s x y)) ≤ (K * arm ν s)^2 := by
  have hp := pairShell_local ν s x y
  refine (hp.integral_abs_evenPart ν).trans ?_
  refine (integral_mono (hp.abs.integrable ν.val)
    (integrable_const ((K * arm ν s)^2)) ?_).trans_eq (by simp)
  intro σ
  dsimp only [pairShell]
  rw [abs_mul, sq]
  exact mul_le_mul (h x σ) (h y σ) (abs_nonneg _) ((abs_nonneg _).trans (h x σ))

theorem replace_pair (ν : CriticalState) (hs : 0 < s) (hxy : 2*s ≤ latticeRadius (x-y))
    (hx : ∀ w ∈ U, s ≤ latticeRadius (w-x)) (hy : ∀ w ∈ U, s ≤ latticeRadius (w-y))
    (hH : SpinLocal U H) :
    (∫ σ, pairSpin x y σ * H σ ∂ν.val.toMeasure) =
      ∫ σ, evenPart (pairShell ν s x y) σ * H σ ∂ν.val.toMeasure := by
  refine paired_even (pairSpin_local x y) (pairShell_local ν s x y) ?_ ?_ hH
  · intro σ
    cases h : σ x <;> cases g : σ y <;> simp [pairSpin, spinValue, h, g]
  intro J hJ
  have hsy : SpinLocal {y} (fun σ => spinValue σ y) := spin_local y
  have h₁ := predict_one ν hs x (hsy.product hJ) (by
    intro w hw
    rcases Finset.mem_union.mp hw with hw|hw
    · rw [Finset.mem_singleton.mp hw, radius_symm]; omega
    exact hx _ hw)
  have h₂ := predict_one ν hs y ((predicted_local ν s x).product hJ) (by
    intro w hw
    rcases Finset.mem_union.mp hw with hw|hw
    · exact shell_outside hxy hw
    exact hy _ hw)
  simp only [pairSpin, pairShell, mul_assoc]
  rw [← h₁]
  simpa only [mul_left_comm (spinValue _ y), mul_left_comm (predicted ν s y _)] using h₂.symm

theorem replace_covariance (ν : CriticalState) (hs : 0 < s) (hxy : 2*s ≤ latticeRadius (x-y))
    (hx : ∀ w ∈ U, s ≤ latticeRadius (w-x)) (hy : ∀ w ∈ U, s ≤ latticeRadius (w-y))
    (hH : SpinLocal U H) :
    spinCov ν (pairSpin x y) H = spinCov ν (evenPart (pairShell ν s x y)) H := by
  have he := replace_pair ν hs hxy hx hy
    (show SpinLocal U (fun _ => 1) from fun _ _ _ => rfl)
  simp only [mul_one] at he
  exact congrArg₂ (· - ·) (replace_pair ν hs hxy hx hy hH)
    (congrArg (· * ∫ σ, H σ ∂ν.val.toMeasure) he)

theorem shell_inner {m : ℕ} (hx : latticeRadius x ≤ m*s)
    (hy : latticeRadius y ≤ m*s) :
    ∀ w ∈ shell x s ∪ shell y s, latticeRadius (w - 0) ≤ s*(m+1) := by
  intro w hw
  have ht (u : Site) (hu : latticeRadius u ≤ m*s) (hw : w ∈ shell u s) :
      latticeRadius (w-0) ≤ s*(m+1) := by
    have h := radius_triangle w u 0
    rw [mem_shell.mp hw, sub_zero u] at h
    rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm s m]
    omega
  exact (Finset.mem_union.mp hw).elim (ht _ hx) (ht _ hy)

theorem far_shell {m : ℕ} (hx : latticeRadius x ≤ m*s) (hr : s*(m+1) ≤ R)
    (hu : ∀ w ∈ U, R ≤ latticeRadius w) : ∀ w ∈ U, s ≤ latticeRadius (w - x) := by
  intro w hw
  have h := radius_triangle w x 0
  rw [sub_zero, sub_zero] at h
  rw [Nat.mul_add, Nat.mul_one, Nat.mul_comm s m] at hr
  have := hu _ hw
  omega

/-- The bound has no singular factor from the distance between the two
inner spins. All magnetic scale dependence is at the outer radius. -/
theorem pair_covariance (ν : CriticalState) (m : ℕ) :
    ∃ (n b : ℕ) (C : ℝ), 0 < n ∧ 2 ≤ b ∧ 0 < C ∧
      ∀ (s R : ℕ), n ≤ s → b*s ≤ R → ∀ x y : Site,
        latticeRadius x ≤ m*s → latticeRadius y ≤ m*s → 2*s ≤ latticeRadius (x-y) →
        ∀ (U : Finset Site) (H : SpinConfiguration → ℝ), SpinLocal U H →
          (∀ w ∈ U, R ≤ latticeRadius w) →
          |spinCov ν (pairSpin x y) H| ≤ C * axialCorrelation ν R * size ν H := by
  obtain ⟨n,K,hn,hK,hk⟩ := predicted_bound ν
  obtain ⟨b,C,hb,hC,hc⟩ := exists_even_exterior ν
  obtain ⟨D,hD,hd⟩ := exists_density_ratio_axial ν
  obtain ⟨P,hP,hp⟩ := Block.exists_axial ν
  let T := K * (Real.sqrt P * ((m+1 : ℕ) : ℝ))
  have hT : 0 < T := by unfold T; positivity
  refine ⟨n, b*(m+1), C*D*T^2, hn, hb.trans (Nat.le_mul_of_pos_right b (Nat.succ_pos m)),
    by positivity, ?_⟩
  intro s R hs hR x y hx hy hxy U H hH hu
  have hs' := hn.trans_le hs
  have hr : 0 < s*(m+1) := Nat.mul_pos hs' (Nat.succ_pos m)
  rw [Nat.mul_assoc, Nat.mul_comm (m+1) s] at hR
  have hle := (Nat.le_mul_of_pos_left _ (show 0 < b by omega)).trans hR
  have hR' := hr.trans_le hle
  have hmem (w : Site) (hw : w ∈ U) : R ≤ latticeRadius (w - 0) := by
    rw [sub_zero]; exact hu _ hw
  have h := hc 0 _ _ hr hR _ _ (shell_inner hx hy) hmem _ _
    (pairShell_local ν s x y).evenPart hH (evenPart_even _)
  rw [replace_covariance ν hs' hxy (far_shell hx hle hu) (far_shell hy hle hu) hH]
  have hsize : size ν (evenPart (pairShell ν s x y)) ≤ (T * arm ν (s*(m+1)))^2 := by
    refine (pairShell_size (hk s hs)).trans (pow_le_pow_left₀
      (mul_nonneg hK.le (arm_pos ν s).le) ?_ _)
    unfold T
    rw [mul_assoc K]
    exact mul_le_mul_of_nonneg_left (Block.arm_ratio hp hP hs' (Nat.succ_pos m)) hK.le
  have hRpos := arm_pos ν R
  have hspos := arm_pos ν (s*(m+1))
  have hsize' := size_nonneg ν (evenPart (pairShell ν s x y))
  have hq : 0 < axialCorrelation ν R := by rw [← arm_sq ν _]; positivity
  have ht : 0 < axialCorrelation ν (s*(m+1)) := by rw [← arm_sq ν _]; positivity
  refine h.trans (mul_le_mul_of_nonneg_right ?_ (size_nonneg ν H))
  refine (mul_le_mul (mul_le_mul_of_nonneg_left (hd _ _ hr hR') hC.le)
    hsize hsize' (by positivity)).trans_eq ?_
  rw [mul_pow, arm_sq ν (s*(m+1))]
  field_simp

end StressTensor.PrimaryShift
end
