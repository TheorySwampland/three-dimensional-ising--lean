module

public import UniqueCFT.Entropy.Inner.Saturation.Probe
public import UniqueCFT.Entropy.Inner.Estimate
public import UniqueCFT.Entropy.Inner.Arm
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! Return the cap estimate to physical coordinates before passing to
a sequence of meshes. The factor from the horizontal sweep cancels the
Jacobian exactly, independently of the chosen probe. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Saturation

open MeasureTheory Set Filter
open scoped Topology

/-- The first arm is the forward sweep. Both lengths are relative to
the physical radius. -/
def maskedContact (S : Finset Site → ℝ) (N : ℕ → ℝ) (m : ℕ → ℝ → ℂ → ℝ)
    (a b : ℝ) (j : ℕ) (r : ℝ) : ℝ :=
  weightedContact S (N j*r) (b*(N j*r)) (a*(N j*r)) (m j (N j*r))

/-- Increment against a fixed physical probe. -/
def probeGain (S : Finset Site → ℝ) (N : ℕ → ℝ) (a : ℝ) (P : Set ℂ)
    (j : ℕ) (r : ℝ) : ℝ :=
  probeInfo S (magnify (N j) P) (N j*r) (a*(N j*r)) -
    probeInfo S (magnify (N j) P) (N j*r) 0

variable {S : Finset Site → ℝ} {N ε : ℕ → ℝ} {m : ℕ → ℝ → ℂ → ℝ}
    {c a b l R : ℝ} {P : Set ℂ}

theorem measurable_maskedContact (S : Finset Site → ℝ) (N : ℕ → ℝ)
    (a b : ℝ) {j : ℕ} {e : ℝ} (hm : Mask (m j) e) :
    Measurable (maskedContact S N m a b j) :=
  (measurable_weightedContact S b a hm).comp (measurable_const.mul measurable_id)

theorem maskedContact_armLaw (h : StripEntropy S c)
    {j : ℕ} {r e : ℝ} (hN : 0 < N j) (hr : 0 < r) (hm : Mask (m j) e)
    (ht : ∀ (u : ℝ) (z : ℂ), m j (N j*r) ((u:ℂ) + z) = m j (N j*r) z) :
    ArmLaw (fun a b => maskedContact S N m a b j r) (N j*r * contactRate S (N j*r)) :=
  relative_armLaw h (mul_pos hN hr) hm ht

private theorem scale_interval {M : ℝ} (hM : 0 < M) {f : ℝ → ℝ}
    (hi : IntegrableOn f (Ico (M*l) (M*R))) :
    IntegrableOn (fun r => f (M*r)) (Ico l R) ∧
      (∫ r in Ico l R, f (M*r)) = M⁻¹ * ∫ r in Ico (M*l) (M*R), f r := by
  have he : (Ico l R).indicator (fun r => f (M*r)) =
      fun r => (Ico (M*l) (M*R)).indicator f (M*r) := by
    funext r
    simp only [Set.indicator,mem_Ico,mul_le_mul_iff_right₀ hM,mul_lt_mul_iff_right₀ hM]
  constructor
  · rw [← integrable_indicator_iff measurableSet_Ico,he]
    exact (hi.integrable_indicator measurableSet_Ico).comp_mul_left' hM.ne'
  · rw [← integral_indicator measurableSet_Ico,he,Measure.integral_comp_mul_left,
      integral_indicator measurableSet_Ico,abs_of_pos (inv_pos.mpr hM),smul_eq_mul]

theorem scaled_probe_loss (h : Submodular S) (h₀ : S ∅ = 0) (hb : SiteBound S c)
    (hP : Window P) (ha : 0 ≤ a) (hu : 0 ≤ b) (hl : 0 < l) (hlR : l ≤ R)
    (hp : ∀ r ∈ Icc l R, closure P ⊆ leftArm r (b*r)) {j : ℕ}
    (hN : 0 < N j) (hm : Mask (m j) (ε j)) (hε : 0 ≤ ε j) :
    IntegrableOn (fun r => max (probeGain S N a P j r - maskedContact S N m a b j r) 0)
      (Ico l R) ∧
      (∫ r in Ico l R, max (probeGain S N a P j r - maskedContact S N m a b j r) 0) ≤
        ε j * (a*R) * probeInfo S (magnify (N j) P) (N j*R) (a*(N j*R)) := by
  have hsub : ∀ t ∈ Icc (N j*l) (N j*R), magnify (N j) P ⊆ wing t (-(b*t)) 0 := by
    intro t ht
    let r := t / N j
    have hr : r ∈ Icc l R :=
      ⟨(le_div_iff₀' hN).mpr ht.1,(div_le_iff₀' hN).mpr ht.2⟩
    have hs := magnify_subset_wing hN (a := -(b*r)) (b := 0)
      (subset_closure.trans (hp r hr))
    rwa [mul_zero,mul_neg,mul_left_comm (N j) b r,show N j*r = t from mul_div_cancel₀ t hN.ne'] at hs
  obtain ⟨hi,he⟩ := probe_loss_integral h h₀ hb (hP.magnify hN) ha hu (mul_pos hN hl)
    (mul_le_mul_of_nonneg_left hlR hN.le) hsub hm hε
  obtain ⟨hi',he'⟩ := scale_interval hN hi
  refine ⟨hi',he'.trans_le ((mul_le_mul_of_nonneg_left he (inv_pos.mpr hN).le).trans_eq ?_)⟩
  field_simp

/-- Uniform upper control at the right endpoint suffices. Its constant
may diverge as the physical probe approaches the boundary. -/
theorem localLoss (h : Submodular S) (h₀ : S ∅ = 0) (hb : SiteBound S c)
    (hP : Window P) (ha : 0 ≤ a) (hu : 0 ≤ b) (hl : 0 < l) (hlR : l ≤ R)
    (hp : ∀ r ∈ Icc l R, closure P ⊆ leftArm r (b*r))
    (hN : Tendsto N atTop atTop) (hm : ∀ j, Mask (m j) (ε j)) (hε : ∀ j, 0 ≤ ε j)
    (he : Tendsto ε atTop (𝓝 0))
    (hbound : ∃ C : ℝ, ∀ᶠ j in atTop,
      probeInfo S (magnify (N j) P) (N j*R) (a*(N j*R)) ≤ C) :
    LocalLoss volume (Ico l R) (probeGain S N a P) (maskedContact S N m a b) := by
  obtain ⟨C,hC⟩ := hbound
  have hg := (hN.eventually (eventually_gt_atTop 0)).mono fun j hj =>
    scaled_probe_loss h h₀ hb hP ha hu hl hlR hp hj (hm j) (hε j)
  refine ⟨measurableSet_Ico,hg.mono fun _ hj => hj.1,?_⟩
  have ht := (he.mul_const (a*R)).mul_const C
  rw [zero_mul,zero_mul] at ht
  refine squeeze_zero' (.of_forall fun _ => integral_nonneg fun _ => le_max_right _ _) ?_ ht
  filter_upwards [hg,hC] with j hj hc
  exact hj.2.trans (mul_le_mul_of_nonneg_left hc (mul_nonneg (hε j)
    (mul_nonneg ha (hl.le.trans hlR))))

end UniqueCFT.Entropy.Sweep.Inner.Saturation
end
