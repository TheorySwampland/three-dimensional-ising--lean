module

public import UniqueCFT.Lattice.Loop.ContactScale
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp

/-!
Opposite quarter sweeps are separated even at the largest permitted
relative width. On a scale-covariant plane their mutual information
depends just on this width. Monotonicity removes all but a countable set
of widths from the two-sided transfer argument.
-/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.ArcLoop

open Filter Set Real MeasureTheory PulseWord.Algebra
open UniqueCFT.Geometry (angleWidth angleWidth_pos)
open scoped Topology

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {M : Set ℂ → VonNeumannAlgebra H}
    {S : Finset Site → ℝ} {N : ℕ → ℝ} {d r R q q' : ℝ}

def firstQuarter (d r : ℝ) := region d r 0 (4*angleWidth)
def secondQuarter (d r : ℝ) := region d r (8*angleWidth) (12*angleWidth)

theorem Gap.quarter_closure (h : Gap d r) :
    Disjoint (closure (firstQuarter d r)) (closure (secondQuarter d r)) := by
  have hp := angleWidth_pos
  apply disjoint_left.mpr
  intro z hz hw
  obtain ⟨θ,hθ,ha⟩ := closed_hit (by linarith) hz
  obtain ⟨φ,hφ,hb⟩ := closed_hit (by linarith) hw
  unfold angleWidth at hθ hφ
  have hh := h.close_closed (by linarith only [hθ.1,hφ.2]) ha hb
  linarith only [hh,hθ.2,hφ.1]

theorem firstQuarter_eq (hd : 0 < R+r) : firstQuarter (R+r) r = loopQuarter R r 1 := by
  rw [firstQuarter,region,path₀ hd,loopQuarter]

theorem secondQuarter_eq (hd : 0 < R+r) : secondQuarter (R+r) r = loopQuarter R r (-1) := by
  rw [secondQuarter,region,path₂ hd,loopQuarter]

private theorem radius_mono {a b : ℝ} (h : q ≤ q') :
    region d q a b ⊆ region d q' a b := by
  intro z hz
  obtain ⟨t,ht,hz⟩ := mem.mp hz
  exact mem.mpr ⟨t,ht,hz.trans_le h⟩

theorem radius_enlarge {a b : ℝ} (hab : a ≤ b) (h : q < q') :
    closure (region d q a b) ⊆ region d q' a b := by
  intro z hz
  obtain ⟨t,ht,hz⟩ := closed_hit hab hz
  exact mem.mpr ⟨t,ht,hz.trans_lt h⟩

def quarterInfo (Ω : H) (M : Set ℂ → VonNeumannAlgebra H) (q : ℝ) :=
  mutualInfo Ω (M (firstQuarter 1 q)) (M (secondQuarter 1 q))

theorem quarterInfo_mono (h : Curve.PairTransfer S N Ω M) (hΩ : ‖Ω‖ = 1) (hm : Monotone M) :
    MonotoneOn (quarterInfo Ω M) (Ioo 0 (2/3)) := by
  intro x _ y hy hxy
  have hd : Gap 1 y := ⟨hy.1,by linarith only [hy.2]⟩
  have hf := h.finite (region_open _ _ _ _) (window _ _ _ _).bounded
    (region_open _ _ _ _) (window _ _ _ _).bounded hd.quarter_closure
  have hu : M (firstQuarter 1 x) ≤ M (firstQuarter 1 y) := hm (radius_mono hxy)
  have hv : M (secondQuarter 1 x) ≤ M (secondQuarter 1 y) := hm (radius_mono hxy)
  exact setIntegral_mono_on (hf.mono hΩ hu hv) hf measurableSet_Ioi
    (fun _ ht => sub_le_sub (resolvent_mono hΩ hu hv ht) le_rfl)

theorem quarterInfo_eq (hΩ : ‖Ω‖ = 1)
    (hs : ∀ s : ℝ, 0 < s → PlanarMap Ω M M (fun z => s • z))
    (hd : 0 < d) (q : ℝ) :
    quarterInfo Ω M q = mutualInfo Ω (M (firstQuarter d (d*q))) (M (secondQuarter d (d*q))) := by
  have he (a b : ℝ) :
      (fun z : ℂ => d • z) ⁻¹' region d (d*q) a b = region 1 q a b := by
    have hi := magnify_region hd 1 q a b
    rw [mul_one] at hi
    rw [← hi,magnify,preimage_image_eq _ (smul_right_injective ℂ hd.ne')]
  obtain ⟨v,hv,hm⟩ := hs d hd
  unfold quarterInfo firstQuarter secondQuarter
  rw [← he,← he (8*angleWidth) (12*angleWidth),
    hm _ (region_open _ _ _ _) (window _ _ _ _).bounded,
    hm _ (region_open _ _ _ _) (window _ _ _ _).bounded]
  simpa only [hv, firstQuarter, secondQuarter] using mutualInfo_conjugate v hΩ
    (M (firstQuarter d (d*q))) (M (secondQuarter d (d*q)))

theorem quarter_limit (h : Curve.PairTransfer S N Ω M) (hΩ : ‖Ω‖ = 1)
    (hs : ∀ s : ℝ, 0 < s → PlanarMap Ω M M (fun z => s • z))
    (hd : 0 < d) (hq : q ∈ Ioo 0 (2/3))
    (hc : ContinuousWithinAt (quarterInfo Ω M) (Ioo 0 (2/3)) q) :
    Tendsto (fun j => Curve.pairMean S (N j) (firstQuarter d (d*q)) (secondQuarter d (d*q)))
      atTop (𝓝 (quarterInfo Ω M q)) := by
  have hg {x : ℝ} (hx : x ∈ Ioo 0 (2/3)) : Gap d (d*x) := by
    refine ⟨mul_pos hd hx.1,?_⟩
    linarith only [mul_lt_mul_of_pos_left hx.2 hd]
  apply tendsto_order.mpr
  constructor
  · intro y hy
    rw [quarterInfo_eq hΩ hs hd] at hy
    exact h.lower (region_open _ _ _ _) (window _ _ _ _).bounded
      (region_open _ _ _ _) (window _ _ _ _).bounded (hg hq).quarter_closure y hy
  intro y hy
  have hu := (hc.continuousAt (isOpen_Ioo.mem_nhds hq)).tendsto.eventually_lt_const hy
  obtain ⟨x,(hx : q < x),hx',hy'⟩ := ((show ∀ᶠ x in 𝓝[>] q, q < x from self_mem_nhdsWithin).and
    (((isOpen_Ioo.eventually_mem hq).and hu).filter_mono nhdsWithin_le_nhds)).exists
  rw [quarterInfo_eq hΩ hs hd] at hy'
  have hp := angleWidth_pos
  exact h.upper (window _ _ _ _) (window _ _ _ _) (region_open _ _ _ _)
    (window _ _ _ _).bounded (region_open _ _ _ _) (window _ _ _ _).bounded
    (radius_enlarge (by linarith) (mul_lt_mul_of_pos_left hx hd))
    (radius_enlarge (by linarith) (mul_lt_mul_of_pos_left hx hd))
    (hg hx').quarter_closure y hy'

theorem sampledQuarter_limit (h : Curve.PairTransfer S N Ω M) (hΩ : ‖Ω‖ = 1)
    (hs : ∀ s : ℝ, 0 < s → PlanarMap Ω M M (fun z => s • z))
    (hd : 0 < R+r) (hq : r/(R+r) ∈ Ioo 0 (2/3))
    (hc : ContinuousWithinAt (quarterInfo Ω M) (Ioo 0 (2/3)) (r/(R+r))) :
    Tendsto (fun j => sampledQuarter S (N j) R r) atTop (𝓝 (quarterInfo Ω M (r/(R+r)))) := by
  have hlim := quarter_limit h hΩ hs hd hq hc
  rw [mul_div_cancel₀ _ hd.ne',firstQuarter_eq hd,secondQuarter_eq hd] at hlim
  exact hlim

end UniqueCFT.Entropy.Sweep.ArcLoop
end
