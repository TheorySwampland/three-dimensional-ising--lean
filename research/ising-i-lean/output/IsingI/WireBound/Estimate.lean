module

public import IsingI.WireBound.Geometry

/-! From the one- and two-terminal separator bounds to long legs in the
same finite, possibly perforated, domain. -/

@[expose] public section
noncomputable section
namespace IsingI.WireBound

open ConstructiveQFT.Model.Ising3D.ScalingLimit Grid
open BoxHit

variable {ν : CriticalState} {m : Magnetization} {g : Pairing}
  {L J r s k : ℕ} {c ε H : ℝ}

/-- The small shell threshold depends solely on the uniform interior
lower bound. -/
def threshold (c : ℝ) := Real.sqrt c / 4

theorem threshold_pos (hc : 0 < c) : 0 < threshold c := by
  unfold threshold
  positivity

theorem threshold_eq (ν : CriticalState) (hc : 0 < c) (hs : 0 < s) :
    16 * (threshold c * Real.sqrt (density ν s))^2 = c * density ν s := by
  rw [threshold, mul_pow, div_pow, Real.sq_sqrt hc.le, Real.sq_sqrt (density_pos ν hs).le]
  ring

/-- The same coefficient enters at each end. -/
def cost (k : ℕ) (H c : ℝ) := (k : ℝ)^2 * H / threshold c

theorem cost_pos (hk : 1 ≤ k) (hH : 1 ≤ H) (hc : 0 < c) : 0 < cost k H c := by
  have := threshold_pos hc
  unfold cost
  positivity

private theorem convert_leg {x z : ℝ} (hr : 0 < r) (hrs : r < s) (hsk : s ≤ k * r)
    (hc : 0 < c) (hx : 0 ≤ x)
    (h : threshold c * Real.sqrt (density ν s) * x ≤ H * z) :
    x ≤ cost k H c / Real.sqrt (density ν r) * z := by
  have hd := Real.sqrt_pos.mpr (density_pos ν hr)
  have ht := threshold_pos hc
  rw [div_mul_eq_mul_div, le_div_iff₀ hd, cost, div_mul_eq_mul_div, le_div_iff₀ ht]
  calc
    _ ≤ x * ((k : ℝ)^2 * Real.sqrt (density ν s)) * threshold c :=
      mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (root_density_le ν hr hrs.le hsk) hx) ht.le
    _ = (k : ℝ)^2 * (threshold c * Real.sqrt (density ν s) * x) := by ring
    _ ≤ (k : ℝ)^2 * (H * z) := mul_le_mul_of_nonneg_left h (sq_nonneg _)
    _ = _ := by ring

/-- The separator estimate on the one-wire graph is absorbed at the good
shell. Harnack is used only on the original, unwired graph. -/
theorem single_of_shell (hr : 0 < r) (hc : 0 < c) (hH : 1 ≤ H)
    (hi : InteriorLower ν L c) (hh : Harnack.Comparison J H)
    (hshell : GoodShell ν m r k (threshold c))
    (hm : ∀ T o i, 0 ≤ m T o r i) (hstep : SingleStep m r) :
    SingleLeg ν m r (buffer L J k) (cost k H c) := by
  intro T o ht y hy hyfar
  have hk : k * r ≤ buffer L J k * r := by
    rw [buffer, Nat.mul_assoc, Nat.add_mul]
    omega
  obtain ⟨s, hrs, hsk, hsmall⟩ := hshell T o ((cube_mono o hk).trans ht)
  have hs := hr.trans hrs
  let u := threshold c * Real.sqrt (density ν s)
  have hu : 0 < u := mul_pos (threshold_pos hc) (Real.sqrt_pos.mpr (density_pos ν hs))
  have hB : 0 ≤ H * G T o y + u * m T o r y :=
    add_nonneg (mul_nonneg (zero_le_one.trans hH) (G_nonneg _ _ _))
      (mul_nonneg hu.le (hm _ _ _))
  have h := hstep T o s hrs ((cube_mono o (room L J hs hsk).1.le).trans ht)
    y hy ((room L J hs hsk).1.trans_le hyfar) _ _ _
    (mul_pos hc (density_pos ν hs)) hu.le hB (shell_lower hi hs hsk ht) hsmall (by
      intro i hi'
      rw [mul_comm (m T o r y)]
      exact add_le_add (shell_upper hh hs hsk ht hyfar i hi')
        (mul_le_mul_of_nonneg_right (hsmall i hi') (hm T o y)))
  rw [← threshold_eq ν hc hs] at h
  exact convert_leg hr hrs hsk hc (hm _ _ _) (absorb_single hu (hm _ _ _) h)

/-- For the second wire, estimate its influence on the first shell using
the single-wire comparison. This retains the same ordinary graph in both
applications of Harnack and allows completely disconnected buffers. -/
theorem double_of_shell (hr : 0 < r) (hk : 1 ≤ k) (hc : 0 < c) (hH : 1 ≤ H)
    (hi : InteriorLower ν L c) (hh : Harnack.Comparison J H)
    (hshell : GoodShell ν m r k (threshold c))
    (hsingle : SingleLeg ν m r (buffer L J k) (cost k H c))
    (hg : ∀ T o p, 0 ≤ g T o p r ∧ g T o p r ≤ 1) (hstep : DoubleStep m g r) :
    DoubleLeg ν g r (buffer L J k) ((cost k H c)^2) := by
  intro T o p ht ht' hfar
  have hkr : k * r ≤ buffer L J k * r := by
    rw [buffer, Nat.mul_assoc, Nat.add_mul]
    omega
  obtain ⟨s, hrs, hsk, hsmall⟩ := hshell T o ((cube_mono o hkr).trans ht)
  have hs := hr.trans hrs
  have hroom := (room L J hs hsk).1
  have hsub := (cube_mono o hroom.le).trans ht
  have hcp := cost_pos hk hH hc
  have hd := Real.sqrt_pos.mpr (density_pos ν hr)
  let u := threshold c * Real.sqrt (density ν s)
  let d := cost k H c / Real.sqrt (density ν r)
  let B := H * (d * G T o p)
  have hu : 0 < u := mul_pos (threshold_pos hc) (Real.sqrt_pos.mpr (density_pos ν hs))
  have hdp : 0 < d := div_pos hcp hd
  have hB : 0 ≤ B := mul_nonneg (zero_le_one.trans hH) (mul_nonneg hdp.le (G_nonneg _ _ _))
  have hother (i : Site) (hi' : latticeRadius (i - o) = s) : m T p r i ≤ B := by
    have hf := radius_triangle p i o
    rw [radius_symm p i] at hf
    have hpi : buffer L J k * r ≤ latticeRadius (i - p) := by omega
    have hpo : buffer L J k * r ≤ latticeRadius (p - o) := by omega
    exact (hsingle T p ht' i (hsub (mem_cube.mpr hi'.le)) hpi).trans
      ((mul_le_mul_of_nonneg_left (shell_upper hh hs hsk ht hpo i hi') hdp.le).trans_eq
        (mul_left_comm d H _))
  obtain ⟨hg₀, hg₁⟩ := hg T o p
  have h := hstep T o p s hrs hsub ((cube_mono p (show r ≤ buffer L J k * r by omega)).trans ht')
    (by omega) _ (u + g T o p r * B) (B + g T o p r * u) (mul_pos hc (density_pos ν hs))
    (by positivity) (by positivity) (shell_lower hi hs hsk ht)
    (fun i h => add_le_add (hsmall i h) (mul_le_mul_of_nonneg_left (hother i h) hg₀))
    (fun i h => add_le_add (hother i h) (mul_le_mul_of_nonneg_left (hsmall i h) hg₀))
  rw [← threshold_eq ν hc hs] at h
  have he : u * g T o p r ≤ B := absorb_double hu hg₁ hB h
  refine (convert_leg (H := H) (z := d * G T o p) hr hrs hsk hc hg₀ he).trans_eq ?_
  change d * (d * G T o p) = _
  rw [← mul_assoc, ← sq]
  unfold d
  rw [div_pow, Real.sq_sqrt (density_pos ν hr).le]

end IsingI.WireBound
end
