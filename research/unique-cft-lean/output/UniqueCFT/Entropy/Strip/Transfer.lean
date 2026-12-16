module

public import UniqueCFT.Entropy.Strip.Upper
public import UniqueCFT.Entropy.Strip.Lower.Transfer
import Mathlib.Tactic.FunProp
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith

/-!
# Transfer of strip rates from finite windows

The upper bound compares only one rectangle carrying fixed positive
slack. Choose the slack first, then a large finite aspect ratio, then
take the lattice limit. Neither convergence of an infinite wedge nor
a convergence rate in the finite-window comparisons is required.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open Filter Set
open scoped Topology

variable {S : Finset Site → ℝ} {b C d C' w θ ξ m η : ℝ}
    {J : ℝ → ℝ → ℝ → ℝ} {i : ℝ → ℝ} {N r : ℕ → ℝ}

/-- In the upper comparison the continuum windows contain the sampled
rectangles with a fixed positive margin. D, L, Z are in units of the
varying physical width. -/
def RectangleUpper (S : Finset Site → ℝ) (J : ℝ → ℝ → ℝ → ℝ) (N r : ℕ → ℝ) (w : ℝ) : Prop :=
  ∀ D L Z ε : ℝ, 0 < D → 0 < L → 0 < Z → 0 < ε → 2*ε < Z*w →
    ∀ y : ℝ, J (D*w+2*ε) (L*w+2*ε) (Z*w-2*ε) < y →
      ∀ᶠ n in atTop, stripMI S (D*(N n*r n)) (L*(N n*r n)) (Z*(N n*r n)) < y

private theorem rescale_gap {a v x y : ℝ} (ha : 0 < a) (hv : 0 < v)
    (hm : 0 < m) (ht : 0 < θ)
    (hx : x ≤ y / (m^2*(a*v)) + 50*C/(m*θ*(a*v)))
    (hy : y < (η-50*C/(m*θ*v)) * (m^2*v)) : a*x < η := by
  have hi := (div_lt_iff₀ (by positivity : 0 < m^2*v)).mpr hy
  have he : a * (y / (m^2*(a*v)) + 50*C/(m*θ*(a*v))) =
      y / (m^2*v) + 50*C/(m*θ*v) := by field_simp
  exact (mul_le_mul_of_nonneg_left hx ha.le).trans_lt
    (he.trans_lt (lt_sub_iff_add_lt.mp hi))

theorem StripEntropy.upper_of_rectangle (h : StripEntropy S b)
    (he : BufferedExterior S C d) (hp : SeparatedStrips S C d) (hc : StripPartition S C d)
    (hC : 0 ≤ C) (hN : Tendsto N atTop atTop) (hr : Tendsto r atTop (𝓝 w))
    (hw : 0 < w) (hu : RectangleUpper S J N r w)
    (ht : 0 < θ) (ht' : 8*θ ≤ 1) (hx : 0 < ξ) (hz : 0 < (1-2*θ)*w-2*ξ) (hm : 8 ≤ m)
    (hη : J ((m+2*θ)*w+2*ξ) ((m^2+m+2*θ)*w+2*ξ) ((1-2*θ)*w-2*ξ) / (m^2*w) +
      50*C/(m*θ*w) < η) :
    ∀ᶠ n in atTop, N n * stripGap S (N n*r n) < η := by
  have hm' : 0 < m := by linarith
  have hi := (div_lt_iff₀ (by positivity : 0 < m^2*w)).mp (lt_sub_iff_add_lt.mpr hη)
  obtain ⟨y, hy, hy'⟩ := exists_between hi
  have hlim : Tendsto (fun n => (η-50*C/(m*θ*r n)) * (m^2*r n)) atTop
      (𝓝 ((η-50*C/(m*θ*w)) * (m^2*w))) :=
    (tendsto_const_nhds.sub (tendsto_const_nhds.div (hr.const_mul (m*θ))
      (by positivity))).mul (hr.const_mul (m^2))
  have hg := hu (m+2*θ) (m^2+m+2*θ) (1-2*θ) ξ (by positivity) (by positivity)
    (by linarith) hx (by linarith) y hy
  have hv : Tendsto (fun n => N n * r n) atTop atTop := hN.atTop_mul_pos hw hr
  filter_upwards [hN.eventually (eventually_gt_atTop 0), hr.eventually_const_lt hw,
    hg, hlim.eventually_const_lt hy', (hv.const_mul_atTop ht).eventually (eventually_ge_atTop d)]
    with n hn hn' hg' hz' hd
  exact rescale_gap hn hn' hm' ht
    (h.gap_upper he hp hc hC (mul_pos hn hn') hm ht ht' hd) (hg'.trans hz')

private theorem choose_interior_width (hi : ContinuousAt i w) (hw : 0 < w) (hη : i w < η) :
    ∃ θ ξ : ℝ, 0 < θ ∧ 8*θ ≤ 1 ∧ 0 < ξ ∧
      0 < (1-2*θ)*w-2*ξ ∧ i ((1-2*θ)*w-2*ξ) < η := by
  have ht : Tendsto (fun θ : ℝ => (1-2*θ)*w-2*(θ*w)) (𝓝[>] 0) (𝓝 w) := by
    have hu : ContinuousWithinAt (fun θ : ℝ => (1-2*θ)*w-2*(θ*w)) (Ioi 0) 0 := by fun_prop
    simpa using hu.tendsto
  have hs : ∀ᶠ θ : ℝ in 𝓝[>] 0, 0 < θ ∧ 8*θ ≤ 1 := by
    filter_upwards [Ioc_mem_nhdsGT (by norm_num : (0:ℝ) < 1/8)] with θ hθ
    exact ⟨hθ.1, by linarith [hθ.2]⟩
  obtain ⟨θ, ⟨hθ, hθ'⟩, hz, h⟩ :=
    (hs.and ((ht.eventually_const_lt hw).and ((hi.tendsto.comp ht).eventually_lt_const hη))).exists
  exact ⟨θ, θ*w, hθ, hθ', mul_pos hθ hw, hz, h⟩

theorem StripEntropy.eventually_stripGap_upper (h : StripEntropy S b)
    (he : BufferedExterior S C d) (hp : SeparatedStrips S C d) (hc : StripPartition S C d)
    (hC : 0 ≤ C) (hN : Tendsto N atTop atTop) (hr : Tendsto r atTop (𝓝 w))
    (hw : 0 < w) (hi : ContinuousAt i w) (hj : RectangleEnvelope J i C')
    (hu : RectangleUpper S J N r w) (hη : i w < η) :
    ∀ᶠ n in atTop, N n * stripGap S (N n*r n) < η := by
  obtain ⟨θ, ξ, ht, ht', hx, hz, hη'⟩ := choose_interior_width hi hw hη
  obtain ⟨u, hu₁, hu₂⟩ := exists_between hη'
  have herr : Tendsto (fun m : ℝ => 50*C/(m*θ*w)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (((tendsto_id : Tendsto (id : ℝ → ℝ) atTop atTop).atTop_mul_const
      ht).atTop_mul_const hw)
  obtain ⟨m, hm, hj', he'⟩ :=
    ((eventually_ge_atTop (8:ℝ)).and ((eventually_diagonal_upper hj hw hz hu₁).and
      (herr.eventually_lt_const (sub_pos.mpr hu₂)))).exists
  exact h.upper_of_rectangle he hp hc hC hN hr hw hu ht ht' hx hz hm
    (by linarith only [hj', he'])

/-- The full limit follows from the two finite-window transfers. -/
theorem StripEntropy.tendsto_stripGap (h : StripEntropy S b)
    (he : BufferedExterior S C d) (hp : SeparatedStrips S C d) (hc : StripPartition S C d)
    (hm : ExteriorMonotone S) (hC : 0 ≤ C) (hN : Tendsto N atTop atTop)
    (hr : Tendsto r atTop (𝓝 w)) (hw : 0 < w) (hi : ContinuousAt i w)
    (hj : RectangleEnvelope J i C') (ha : RectangleApproximation J i)
    (hu : RectangleUpper S J N r w) (hl : RectangleLower S J N r w) :
    Tendsto (fun n => N n * stripGap S (N n*r n)) atTop (𝓝 (i w)) :=
  tendsto_order.mpr ⟨fun _ hζ => h.eventually_stripGap_lower hm he hN hr hw hi ha hl hζ,
    fun _ hη => h.eventually_stripGap_upper he hp hc hC hN hr hw hi hj hu hη⟩

end UniqueCFT.Entropy.Sweep
end
