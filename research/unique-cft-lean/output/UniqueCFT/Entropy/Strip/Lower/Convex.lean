module

public import UniqueCFT.Entropy.TubeConcavity
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-! The four-corner inequality in null coordinates implies convexity
of the rate in logarithmic separation. The inverse-distance bound is
only used to control the rate on each positive ray. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set Filter
open scoped Topology

open Real

/-- Mixed differences for two independent nested wedge edges. -/
def LogFourCorner (i : ℝ → ℝ) : Prop :=
  ∀ a A b B : ℝ, 0 < a → a < A → 0 < b → b < B →
    0 ≤ i (√(a*b)) - i (√(A*b)) - i (√(a*B)) + i (√(A*B))

/-- The mixed difference passes to the rate from finite pairs. -/
theorem logFourCorner_of_limits {i : ℝ → ℝ} (I : ℝ → ℝ → ℝ → ℝ)
    (hlim : ∀ a b : ℝ, 0 < a → 0 < b →
      Tendsto (fun L : ℝ => I L a b / L) atTop (𝓝 (i (√(a*b)))))
    (hmi : ∀ a A b B : ℝ, 0 < a → a < A → 0 < b → b < B →
      ∀ᶠ L : ℝ in atTop, 0 ≤ I L a b - I L A b - I L a B + I L A B) :
    LogFourCorner i := by
  intro a A b B ha haA hb hbB
  have hA := ha.trans haA
  have hB := hb.trans hbB
  apply ge_of_tendsto ((((hlim a b ha hb).sub (hlim A b hA hb)).sub
    (hlim a B ha hB)).add (hlim A B hA hB))
  filter_upwards [hmi a A b B ha haA hb hbB, eventually_gt_atTop (0 : ℝ)] with L hL hp
  rw [← sub_div, ← sub_div, ← add_div]
  exact div_nonneg hL hp.le

variable {i : ℝ → ℝ} {C w : ℝ}

private theorem sqrt_exp_pair (x y : ℝ) : √(exp x * exp y) = exp ((x+y)/2) := by
  rw [← exp_add]
  have he : exp (x+y) = exp ((x+y)/2)^2 := by
    rw [sq, ← exp_add]
    congr 1
    ring
  rw [he, sqrt_sq (exp_pos _).le]

theorem LogFourCorner.midpoint (h : LogFourCorner i) (x y : ℝ) :
    2 * i (exp ((x+y)/2)) ≤ i (exp x) + i (exp y) := by
  have hbase (a b : ℝ) (hab : a < b) :
      2 * i (exp ((a+b)/2)) ≤ i (exp a) + i (exp b) := by
    have ht := h _ _ _ _ (exp_pos _) (exp_lt_exp.mpr hab) (exp_pos _) (exp_lt_exp.mpr hab)
    simp only [sqrt_exp_pair, show (a + a) / 2 = a by ring, show (b + b) / 2 = b by ring,
      add_comm b a] at ht
    linarith only [ht]
  rcases lt_trichotomy x y with hxy | rfl | hyx
  · exact hbase x y hxy
  · rw [show (x+x)/2 = x by ring, two_mul]
  · rw [add_comm x y, add_comm (i _)]
    exact hbase y x hyx

/-- The logarithmic rate is convex on the whole real axis. The bound
on each ray supplies local boundedness without assuming continuity. -/
theorem LogFourCorner.convex (h : LogFourCorner i) (hC : 0 ≤ C)
    (hu : ∀ z : ℝ, 0 < z → i z ≤ C / z) :
    ConvexOn ℝ univ (i ∘ exp) := by
  refine ⟨convex_univ, ?_⟩
  intro x _ y _ a b ha hb hab
  let t := min x y
  let f := fun u : ℝ => C / exp t - i (exp u)
  have hc : ConcaveOn ℝ (Ici t) f := by
    apply concaveOn_of_midpoint_nonneg (convex_Ici _)
    · intro u hu'
      exact sub_nonneg.mpr ((hu _ (exp_pos _)).trans
        (div_le_div_of_nonneg_left hC (exp_pos t) (exp_le_exp.mpr hu')))
    · intro u _ v _
      dsimp only [f]
      linarith only [h.midpoint u v]
  have he := hc.2 (show x ∈ Ici t from min_le_left _ _)
    (show y ∈ Ici t from min_le_right _ _) ha hb hab
  simp only [Function.comp_apply, f, smul_eq_mul] at he ⊢
  linarith only [he, congrArg (· * (C / exp t)) hab]

theorem LogFourCorner.continuousAt (h : LogFourCorner i) (hC : 0 ≤ C)
    (hu : ∀ z : ℝ, 0 < z → i z ≤ C / z) (hw : 0 < w) :
    ContinuousAt i w := by
  have hc := (h.convex hC hu).continuousOn isOpen_univ
  have ht := (hc.continuousAt (univ_mem (f := 𝓝 (log w)))).comp
    (continuousAt_log hw.ne')
  refine ht.congr ?_
  filter_upwards [lt_mem_nhds hw] with x hx
  simp only [Function.comp_apply, exp_log hx]

/-- A strictly positive rate with inverse-distance decay must decrease
strictly in logarithmic separation. -/
theorem LogFourCorner.strictAnti (h : LogFourCorner i) (hC : 0 ≤ C)
    (hu : ∀ z : ℝ, 0 < z → i z ≤ C / z) (hp : ∀ z : ℝ, 0 < z → 0 < i z) :
    StrictAnti (i ∘ exp) := by
  intro x y hxy
  have ht : Tendsto (fun z : ℝ => C / exp z) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop tendsto_exp_atTop
  obtain ⟨z, hyz, hz⟩ := ((eventually_gt_atTop y).and
    (ht.eventually_lt_const (hp _ (exp_pos x)))).exists
  have hxz := sub_pos.mpr (hxy.trans hyz)
  let a := (z-y)/(z-x)
  let b := (y-x)/(z-x)
  have ha : 0 < a := div_pos (sub_pos.mpr hyz) hxz
  have hb : 0 < b := div_pos (sub_pos.mpr hxy) hxz
  have he : a + b = 1 := by unfold a b; field_simp; ring
  have hc := (h.convex hC hu).2 (mem_univ x) (mem_univ z) ha.le hb.le he
  simp only [Function.comp_apply, smul_eq_mul] at hc ⊢
  rw [show a*x+b*z = y by unfold a b; field_simp; ring] at hc
  have hm := mul_lt_mul_of_pos_left ((hu (exp z) (exp_pos z)).trans_lt hz) hb
  exact hc.trans_lt (by linarith only [hm, congrArg (· * i (exp x)) he])

end UniqueCFT.Entropy.Sweep
end
