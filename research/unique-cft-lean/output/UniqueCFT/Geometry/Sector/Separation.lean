module

public import UniqueCFT.Geometry.Sector.Puncture
public import UniqueCFT.Geometry.Wedge.Covariance
import Mathlib.Order.Interval.Set.Infinite
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Finite narrow openings in a truncated cone

On the angular complement of the openings, the cone has uniformly
small depth. Near each exceptional angle use one fixed nearby ordinary
angle. The two spacelike margins, at the apex and at the exceptional
tip, give a strict inequality that persists in a full neighborhood.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Sector

open Wedge RayCut Set Filter
open scoped Topology

variable {p q : Point} {c d B z y : ℝ} {F : ℕ → Profile} {ε : ℕ → ℝ} {Z : Finset ℝ}

private def angle (q : Point) := q.2.1 / depth 0 q

private def gap (p q : Point) := (p.1-q.1)*(p.2.2-q.2.2)+(p.2.1-q.2.1)^2

private def margin (d B : ℝ) (p : Point) (z y : ℝ) :=
  (d * depth 0 p - 1) * gap p (tip B z) - B * depth 0 p * (y-z)^2

private theorem coords (h : 0 < depth 0 q) :
    q.2.1 = depth 0 q * angle q ∧
    q.2.2 = height 0 q + depth 0 q * (angle q)^2 := by
  unfold height angle
  constructor <;> field_simp
  ring

private theorem apex (h : 0 < depth 0 p) (he : height 0 p < 0) :
    0 < gap p (tip 0 z) := by
  have hu : p.2.2 * depth 0 p < p.2.1 ^ 2 := (lt_div_iff₀ h).mp (sub_neg.mp he)
  simp only [gap,tip,depth] at hu ⊢
  linarith only [hu]

private theorem signs (hq : 0 < depth 0 q) (p : Point) (B : ℝ) :
    depth 0 p * gap p q =
      depth 0 q * (p.2.1 - depth 0 p * angle q)^2 +
        (depth 0 p - depth 0 q) * (depth 0 p * height 0 q + gap p (tip 0 (angle q))) ∧
    depth 0 q * (gap p (tip B (angle q)) - B * height 0 q) =
      B * gap p q - (B - depth 0 q) * gap p (tip 0 (angle q)) -
        B * depth 0 p * height 0 q := by
  have hx : gap p q = (depth 0 q - depth 0 p) *
      (p.2.2 - (height 0 q + depth 0 q * (angle q)^2)) +
      (p.2.1 - depth 0 q * angle q)^2 := by
    rw [gap, (coords hq).1, (coords hq).2]
    rw [show p.1-q.1 = depth 0 q - depth 0 p by unfold depth; ring]
  rw [hx]
  have hp : p.1 = -depth 0 p := by unfold depth; ring
  unfold gap tip
  rw [hp]
  constructor <;> ring

private theorem shallow (hp : 0 < depth 0 p) (he : height 0 p < 0)
    {f : Profile} (hq : q ∈ cone f) (hs : depth 0 q < depth 0 p) : spacelike p q := by
  have hd := cone_depth hq
  change 0 < gap p q
  apply pos_of_mul_pos_right _ hp.le
  rw [(signs hd p 0).1]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hd.le (sq_nonneg _))
    (mul_pos (sub_pos.mpr hs) (add_pos (mul_pos hp (cone_height hq)) (apex hp he)))

private theorem center {f : Profile} (hq : q ∈ cone f) : f (angle q) ≤ (depth 0 q)⁻¹ := by
  simpa only [price, angle, sub_self, zero_pow (by decide : 2 ≠ 0), zero_div, add_zero] using
    cone_le hq (angle q)

private theorem sampled (hd : 0 < d) (hp : p ∈ exterior d⁻¹)
    (hB : 0 < B) {f : Profile} (hq : q ∈ cone f) (hs : depth 0 q ≤ B)
    (hy : f y = d) (hm : 0 < margin d B p (angle q) y) : spacelike p q := by
  have h := (inv_pos.mpr hd).trans hp.1
  have he := sub_pos.mpr ((inv_lt_iff_one_lt_mul₀' hd).mp hp.1)
  have hu := cone_depth hq
  have hw := cone_height hq
  rcases lt_or_ge (depth 0 q) (depth 0 p) with hlt | hle
  · exact shallow h hp.2 hq hlt
  have h₁ : (d - (depth 0 p)⁻¹) * height 0 q ≤ (y-angle q)^2 := by
    apply (le_div_iff₀ hw).mp
    have h₂ : d ≤ (depth 0 q)⁻¹ + (y-angle q)^2 / height 0 q := hy ▸ cone_le hq y
    linarith only [h₂,inv_anti₀ h hle]
  have h₂ : (d*depth 0 p-1)*height 0 q ≤ depth 0 p * (y-angle q)^2 := by
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left h₁ h.le)
    rw [← mul_assoc,mul_sub,mul_inv_cancel₀ h.ne',mul_comm (depth 0 p)]
  have h₃ : 0 < gap p (tip B (angle q)) - B * height 0 q := by
    apply pos_of_mul_pos_right _ he.le
    unfold margin at hm
    linarith only [hm,mul_le_mul_of_nonneg_left h₂ hB.le]
  change 0 < gap p q
  apply pos_of_mul_pos_right _ hB.le
  linarith only [(signs hu p B).2, mul_pos hu h₃,
    mul_nonneg (sub_nonneg.mpr hs) (apex (z := angle q) h hp.2).le,
    mul_pos (mul_pos hB h) hw]

private theorem fixed_sample (hd : 0 < d) (hp : p ∈ exterior d⁻¹)
    (hz : spacelike p (tip B z)) (Z : Finset ℝ) :
    ∃ y : ℝ, y ∉ Z ∧ ∃ r : ℝ, 0 < r ∧ ∀ p' ∈ Metric.ball p r,
      ∀ z' : ℝ, |z'-z| < r → 0 < margin d B p' z' y := by
  have hm : 0 < margin d B p z z := by
    simp only [margin,sub_self,zero_pow (by decide : 2 ≠ 0),mul_zero,sub_zero]
    exact mul_pos (sub_pos.mpr ((inv_lt_iff_one_lt_mul₀' hd).mp hp.1)) hz
  have h : IsOpen {t : Point × ℝ × ℝ | 0 < margin d B t.1 t.2.1 t.2.2} := by
    apply isOpen_lt continuous_const
    unfold margin gap tip depth
    fun_prop
  obtain ⟨r,hr,hs⟩ := Metric.isOpen_iff.mp h (p,z,z) hm
  obtain ⟨y,hy,hn⟩ := (Ioo_infinite (show z < z+r from lt_add_of_pos_right z hr)).exists_notMem_finset Z
  refine ⟨y,hn,r,hr,fun p' hp' z' hz' => hs (a := (p',z',y)) ?_⟩
  rw [Metric.mem_ball,Prod.dist_eq,max_lt_iff]
  refine ⟨hp',?_⟩
  change dist (z',y) (z,z) < r
  rw [Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq,abs_of_pos (sub_pos.mpr hy.1)]
  exact ⟨hz',by linarith only [hy.2]⟩

theorem separation (hc : 0 < c) (hd : c ≤ d) (hlo : ∀ n, const c ≤ F n)
    (he : Tendsto ε atTop (𝓝 0))
    (hF : ∀ n y, (∀ z ∈ Z, ε n ≤ |y-z|) → F n y = d)
    (hp : p ∈ punctured d⁻¹ c⁻¹ Z) :
    ∃ T : Set Point, IsOpen T ∧ p ∈ T ∧
      ∀ᶠ n in atTop, ∀ p' ∈ T, ∀ q ∈ cone (F n), spacelike p' q := by
  have hd' := hc.trans_le hd
  have hA := inv_pos.mpr hd'
  have hB := inv_pos.mpr hc
  choose a ha r hr hs using fun z : Z => fixed_sample hd' hp.1 (hp.2 _ z.property) Z
  have ht (z : Z) : ∀ᶠ n in atTop, ε n < r z ∧ F n (a z) = d := by
    have hu : ∀ᶠ n in atTop, ∀ y ∈ Z, ε n ≤ |a z-y| :=
      Z.finite_toSet.eventually_all.mpr (fun y hy =>
        (he.eventually_lt_const (abs_pos.mpr (sub_ne_zero.mpr
          (show a z ≠ y from fun e => ha z (e.symm ▸ hy))))).mono fun _ h => h.le)
    exact (he.eventually_lt_const (hr z)).and (hu.mono fun n hn => hF n _ hn)
  let T := exterior d⁻¹ ∩ ⋂ z : Z, Metric.ball p (r z)
  refine ⟨T,(isOpen_exterior hA).inter (isOpen_iInter_of_finite fun _ => Metric.isOpen_ball),
    ⟨hp.1,mem_iInter.mpr fun z => Metric.mem_ball_self (hr z)⟩,?_⟩
  filter_upwards [eventually_all.mpr ht] with n hn
  intro p' hp' q hq
  have hq' := center hq
  have hb := (le_inv_comm₀ (cone_depth hq) hc).mpr ((hlo n (angle q)).trans hq')
  by_cases hx : ∃ z : Z, |angle q - z.val| < ε n
  · obtain ⟨z,hz⟩ := hx
    exact sampled hd' hp'.1 hB hq hb (hn z).2
      (hs z p' (mem_iInter.mp hp'.2 z) _ (hz.trans (hn z).1))
  have hy := hF n (angle q) (fun z hz => le_of_not_gt (fun h => hx ⟨⟨z,hz⟩,h⟩))
  have hl := (le_inv_comm₀ (cone_depth hq) hd').mpr (hy.symm.le.trans hq')
  exact shallow (hA.trans hp'.1.1) hp'.1.2 hq (hl.trans_lt hp'.1.1)

/-- The same starting index works on a full open neighborhood of
a fixed compact subset of the punctured exterior. -/
theorem separation_compact (hc : 0 < c) (hd : c ≤ d) (hlo : ∀ n, const c ≤ F n)
    (he : Tendsto ε atTop (𝓝 0))
    (hF : ∀ n y, (∀ z ∈ Z, ε n ≤ |y-z|) → F n y = d)
    {K : Set Point} (hk : IsCompact K) (hs : K ⊆ punctured d⁻¹ c⁻¹ Z) :
    ∃ T : Set Point, IsOpen T ∧ K ⊆ T ∧
      ∀ᶠ n in atTop, ∀ p' ∈ T, ∀ q ∈ cone (F n), spacelike p' q := by
  choose T ho hi ht using fun p : K => separation hc hd hlo he hF (hs p.property)
  obtain ⟨s,hcover⟩ := hk.elim_finite_subcover T ho
    (fun x hx => mem_iUnion.mpr ⟨⟨x,hx⟩,hi _⟩)
  refine ⟨_,isOpen_biUnion (fun i _ => ho i),hcover,?_⟩
  have hu : ∀ᶠ n in atTop, ∀ i ∈ s, ∀ p' ∈ T i, ∀ q ∈ cone (F n), spacelike p' q :=
    s.finite_toSet.eventually_all.mpr (fun i _ => ht i)
  filter_upwards [hu] with n hn
  intro p hp
  obtain ⟨i,hi,hp'⟩ := mem_iUnion₂.mp hp
  exact hn i hi _ hp'

end UniqueCFT.Geometry.Sector
end
