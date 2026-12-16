module

public import UniqueCFT.Entropy.Inner.Polygon.Corridor
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Every occupied horizontal fiber of an open bounded convex window
adds exactly the same length when extended. Hence the initial
directional slope is finite even at the endpoint. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Polygon

open MeasureTheory Set Filter Metric
open scoped Topology

open Real TwoSided
open UniqueCFT.Geometry.Polygon

variable {S : Finset Site → ℝ} {A : Set ℂ} {M c q y t : ℝ}

private def fiber (A : Set ℂ) (y : ℝ) := {x : ℝ | Complex.mk x y ∈ A}

private theorem fiber_convex (hc : Convex ℝ A) (y : ℝ) : Convex ℝ (fiber A y) := by
  intro a ha b hb u v hu hv huv
  change Complex.mk (u*a+v*b) y ∈ A
  have he : Complex.mk (u*a+v*b) y = u • Complex.mk a y + v • Complex.mk b y := by
    apply Complex.ext <;> simp [Complex.real_smul]
    linarith only [congrArg (fun t => t*y) huv]
  rw [he]
  exact hc ha hb hu hv huv

private theorem fiber_bounds (hw : Window A) (ho : IsOpen A) (y : ℝ) :
    BddAbove (fiber A y) ∧ ∀ x ∈ fiber A y, x < sSup (fiber A y) := by
  obtain ⟨R,hR⟩ := isBounded_iff_forall_norm_le.mp hw.bounded
  have hb : BddAbove (fiber A y) :=
    ⟨R,fun x hx => (le_abs_self x).trans
      ((Complex.abs_re_le_norm (Complex.mk x y)).trans (hR _ hx))⟩
  refine ⟨hb,?_⟩
  intro x hx
  have hm : IsOpen (fiber A y) := ho.preimage (show Continuous (fun t => Complex.mk t y) from
    Complex.equivRealProdCLM.symm.continuous.comp (continuous_id.prodMk continuous_const))
  have he : ∀ᶠ u in 𝓝[>] x, u ∈ fiber A y := mem_nhdsWithin_of_mem_nhds (hm.mem_nhds hx)
  obtain ⟨u,hu,hux⟩ := (he.and self_mem_nhdsWithin).exists
  exact (show x < u from hux).trans_le (le_csSup hb hu)

/-- The new part of a single horizontal fiber is half open, even
though both windows themselves are open. -/
private theorem fiber_increment (hw : Window A) (ho : IsOpen A) (hc : Convex ℝ A)
    (ha : Complex.im '' A = Ioo (-q) q) (t x y : ℝ) :
    Complex.mk x y ∈ extend A 0 t \ A ↔
      |y| < q ∧ x ∈ Ico (sSup (fiber A y)) (sSup (fiber A y) + t) := by
  obtain ⟨hb,hs⟩ := fiber_bounds hw ho y
  have he (u : ℝ) : Complex.mk x y - (u:ℂ) = Complex.mk (x-u) y := by
    apply Complex.ext <;> simp
  constructor
  · rintro ⟨⟨u,hu,hz⟩, hx⟩
    rw [he] at hz
    have hm : x-u ∈ fiber A y := hz
    have hy : y ∈ Complex.im '' A := ⟨_,hz,rfl⟩
    rw [ha] at hy
    refine ⟨abs_lt.mpr hy,csSup_le ⟨_,hm⟩ ?_,by linarith only [hs _ hm,hu.2]⟩
    intro b h
    exact le_of_not_gt fun hx' =>
      hx ((fiber_convex hc y).ordConnected.out hm h ⟨sub_le_self _ hu.1,hx'.le⟩)
  · rintro ⟨hy,hx,hx'⟩
    have hm : (fiber A y).Nonempty := by
      have hu := abs_lt.mp hy
      change y ∈ Ioo (-q) q at hu
      rw [← ha] at hu
      obtain ⟨z,hz,rfl⟩ := hu
      exact ⟨z.re,hz⟩
    obtain ⟨b,hb,hb'⟩ := exists_lt_of_lt_csSup hm
      (show x-t < sSup (fiber A y) by linarith only [hx'])
    refine ⟨⟨x-b, ⟨by linarith only [hs _ hb,hx], by linarith only [hb']⟩,?_⟩,
      fun h => hx.not_gt (hs x h)⟩
    rw [he,sub_sub_cancel]
    exact hb

theorem area_extend (hw : Window A) (ho : IsOpen A) (hc : Convex ℝ A)
    (ha : Complex.im '' A = Ioo (-q) q) (hq : 0 ≤ q) (ht : 0 ≤ t) :
    volume.real (extend A 0 t \ A) = t * (2*q) :=
  area_of_slices ((window_extend hw ho _ _).sdiff hw) hq ht
    fun y => ⟨sSup (fiber A y),fun x => fiber_increment hw ho hc ha t x y⟩

theorem aligned_convex (hc : Convex ℝ A) (c : ℝ) : Convex ℝ (aligned c A) := by
  intro a ha b hb u v hu hv huv
  let z := (c:ℂ)*Complex.I
  change z + (u • a + v • b) ∈ A
  have he : z + (u • a + v • b) = u • (z+a) + v • (z+b) := by
    rw [smul_add,smul_add,add_add_add_comm,← add_smul,huv,one_smul]
  rw [he]
  exact hc ha hb hu hv huv

theorem elongated_bound (h : StripEntropy S M) (hw : Window A) (ho : IsOpen A)
    (hc : Convex ℝ A) (ha : Complex.im '' A = Ioo (c-q) (c+q)) (hq : 0 ≤ q)
    (ht : 0 ≤ t) :
    |elongated S A t - elongated S A 0| ≤ t * (2*q*M) := by
  have he := average_abs_sub_le h.site
    (window_extend (aligned_window hw c) (aligned_open ho c) 0 t) (aligned_window hw c)
  rw [area_extend (aligned_window hw c) (aligned_open ho c) (aligned_convex hc c)
    (aligned_height ha) hq ht, sdiff_eq_empty.mpr (subset_extend le_rfl ht _),
    measureReal_empty,add_zero,mul_assoc] at he
  rw [← elongated_aligned h.translate hw ho c t,← elongated_aligned h.translate hw ho c 0,
    elongated_zero]
  exact he

end UniqueCFT.Entropy.Sweep.Inner.Polygon
end
