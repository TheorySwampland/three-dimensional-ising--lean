module

public import UniqueCFT.Entropy.TubeStrip
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
# Dependence of the averaged strip entropy on width

Translations of two overlapping strips give midpoint concavity at each
finite length. There is no need to divide a strip along a line containing
lattice sites. The infinite-length rate inherits concavity and is monotone.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Set Filter
open scoped Topology

variable {S : Finset Site → ℝ} {b x y : ℝ}

/-- A rectangle at a prescribed vertical position, with horizontal span (0,l). -/
def band (a d l : ℝ) : Set ℂ :=
  {z | a < z.im ∧ z.im < d ∧ 0 < z.re ∧ z.re < l}

theorem mem_band {a d l : ℝ} {z : ℂ} :
    z ∈ band a d l ↔ a < z.im ∧ z.im < d ∧ 0 < z.re ∧ z.re < l := Iff.rfl

theorem window_band (a d l : ℝ) : Window (band a d l) := by
  refine ⟨((isOpen_lt continuous_const Complex.continuous_im).inter
    ((isOpen_lt Complex.continuous_im continuous_const).inter
      ((isOpen_lt continuous_const Complex.continuous_re).inter
        (isOpen_lt Complex.continuous_re continuous_const)))).measurableSet,
    (window_strip (max (-a) d) 0 l).bounded.subset ?_⟩
  rintro z ⟨ha, hd, hr⟩
  exact ⟨abs_lt.mpr ⟨by linarith [le_max_left (-a) d], hd.trans_le (le_max_right _ _)⟩, hr⟩

theorem average_band (hs : TranslationInvariant S) (a d l : ℝ) :
    average S (band a d l) = stripCost S (d-a) l := by
  apply average_translate hs (window_strip _ _ _) (window_band _ _ _)
    (⟨0, -(a+d)/2⟩ : ℂ)
  intro z
  simp only [mem_band, mem_strip, Complex.add_re, Complex.add_im, zero_add, abs_lt]
  constructor
  · rintro ⟨ha, hd, hr⟩
    exact ⟨⟨by linarith, by linarith⟩, hr⟩
  · rintro ⟨⟨ha, hd⟩, hr⟩
    exact ⟨by linarith, by linarith, hr⟩

private theorem stripCost_midpoint_le (h : Submodular S) (hs : TranslationInvariant S)
    (hx : 0 < x) (hxy : x ≤ y) (l : ℝ) :
    stripCost S x l + stripCost S y l ≤ 2 * stripCost S ((x+y)/2) l := by
  let u := (y-x)/2
  let v := (x+y)/2
  have hi : band 0 v l ∩ band u y l = band u v l := by
    ext z
    simp only [mem_inter_iff, mem_band]
    constructor
    · exact fun ⟨⟨_, hv, hr⟩, ⟨hu, _⟩⟩ => ⟨hu, hv, hr⟩
    · rintro ⟨hu, hv, hr⟩
      exact ⟨⟨by unfold u at hu; linarith, hv, hr⟩,
        ⟨hu, by unfold v at hv; linarith, hr⟩⟩
  have hu : band 0 v l ∪ band u y l = band 0 y l := by
    ext z
    simp only [mem_union, mem_band]
    constructor
    · rintro (⟨ha, hb, hr⟩ | ⟨ha, hb, hr⟩)
      · exact ⟨ha, by unfold v at hb; linarith, hr⟩
      · exact ⟨by unfold u at ha; linarith, hb, hr⟩
    · rintro ⟨ha, hb, hr⟩
      rcases lt_or_ge z.im v with hv | hv
      · exact Or.inl ⟨ha, hv, hr⟩
      · exact Or.inr ⟨by unfold u; unfold v at hv; linarith, hb, hr⟩
  have hm := average_submodular h (window_band 0 v l) (window_band u y l)
  rw [hi, hu, average_band hs, average_band hs, average_band hs, average_band hs,
    show v-u = x by unfold u v; ring, show y-u = v by unfold u v; ring,
    sub_zero, sub_zero, ← two_mul] at hm
  exact hm

theorem stripCost_concave_width (h : Submodular S) (hs : TranslationInvariant S)
    (hp : ∀ s, 0 ≤ S s) (l : ℝ) : ConcaveOn ℝ (Ioi 0) (fun w => stripCost S w l) := by
  apply concaveOn_of_midpoint_nonneg (convex_Ioi _) (fun _ _ => average_nonneg hp _)
  intro x hx y hy
  rcases le_total x y with hxy | hyx
  · exact stripCost_midpoint_le h hs hx hxy l
  · rw [add_comm, add_comm x y]
    exact stripCost_midpoint_le h hs hy hyx l

theorem stripRate_nonneg (h : Submodular S) (hs : TranslationInvariant S)
    (hp : ∀ s, 0 ≤ S s) (hb : SiteBound S b) (hx : 0 ≤ x) :
    0 ≤ stripRate S x := by
  apply ge_of_tendsto (tendsto_stripRate h hs hp hb hx)
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with l hl
  exact div_nonneg (average_nonneg hp _) hl

theorem stripRate_concave (h : Submodular S) (hs : TranslationInvariant S)
    (hp : ∀ s, 0 ≤ S s) (hb : SiteBound S b) : ConcaveOn ℝ (Ioi 0) (stripRate S) := by
  refine ⟨convex_Ioi _, ?_⟩
  intro x hx y hy u v hu hv huv
  have hw := convex_Ioi (0 : ℝ) hx hy hu hv huv
  apply le_of_tendsto_of_tendsto
    (((tendsto_stripRate h hs hp hb (le_of_lt hx)).const_smul u).add
      ((tendsto_stripRate h hs hp hb (le_of_lt hy)).const_smul v))
    (tendsto_stripRate h hs hp hb (le_of_lt hw))
  filter_upwards [eventually_ge_atTop (0 : ℝ)] with l hl
  simpa only [smul_eq_mul, add_div, mul_div_assoc] using div_le_div_of_nonneg_right
    ((stripCost_concave_width h hs hp l).2 hx hy hu hv huv) hl

/-- A nonnegative concave function on a positive ray cannot have
a negative secant slope. -/
theorem monotoneOn_of_concave_nonneg {f : ℝ → ℝ} (hc : ConcaveOn ℝ (Ioi 0) f)
    (hp : ∀ x, 0 < x → 0 ≤ f x) : MonotoneOn f (Ioi 0) := by
  intro x hx y hy hxy
  by_contra! h
  have hy' := hp y hy
  have hx' : 0 < f x := hy'.trans_lt h
  let t := (f x - f y) / (2*f x)
  have ht : 0 < t := div_pos (sub_pos.mpr h) (by positivity)
  have ht' : 0 ≤ 1 - t := sub_nonneg.mpr ((div_le_iff₀ (by positivity : 0 < 2*f x)).mpr
    (by linarith))
  let z := x + (y-x)/t
  have hz : 0 < z := add_pos_of_pos_of_nonneg hx (div_nonneg (sub_nonneg.mpr hxy) ht.le)
  have he : (1-t) • x + t • z = y := by
    simp only [smul_eq_mul, z]
    field_simp
    ring
  have hh := hc.2 hx (show z ∈ Ioi 0 from hz) ht' ht.le (sub_add_cancel 1 t)
  rw [he, smul_eq_mul, smul_eq_mul] at hh
  have htf : t * f x = (f x - f y) / 2 := by
    dsimp only [t]
    field_simp
  linarith [mul_nonneg ht.le (hp z hz)]

theorem stripRate_monotone (h : Submodular S) (hs : TranslationInvariant S)
    (hp : ∀ s, 0 ≤ S s) (hb : SiteBound S b) : MonotoneOn (stripRate S) (Ioi 0) :=
  monotoneOn_of_concave_nonneg (stripRate_concave h hs hp hb)
    fun _ hw => stripRate_nonneg h hs hp hb hw.le

end UniqueCFT.Entropy.Sweep
end
