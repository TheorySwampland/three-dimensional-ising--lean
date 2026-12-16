module

public import UniqueCFT.Entropy.Inner.Crown.SweepClock
public import UniqueCFT.Entropy.Inner.Crown.SweepOrder
public import UniqueCFT.Entropy.Inner.Crown.Average

/-! The finite chain uses the actual sample, including all earlier
points of the upper part in the history.  Its rotation and translation
average is an ordinary area integral of rooted information. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Crown.Layout

open Set Real MeasureTheory UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner

variable (g : Layout) (S : Finset Site → ℝ)

def gain (b : ℝ) (a : Circle) (z : ℂ) :=
  siteGain S (sites (rootSample a z) (g.outerPart b))
    (sites (rootSample a z) (g.history b (g.atRadius z))) 0

def amount (b : ℝ) (z : ℂ) := ∫ a, g.gain S b a z ∂orientation

theorem measurable_gain (b : ℝ) : Measurable (Function.uncurry (g.gain S b)) := by
  apply measurable_siteGain S ((measurable_sites (g.window_outerPart b)).comp measurable_rootSample)
  apply measurable_finset_iff.mpr
  intro i
  have hm (A : Set ℂ) (hA : Window A) :
      MeasurableSet {p : Circle × ℂ | position (rootSample p.1 p.2) i ∈ A} :=
    hA.measurable.preimage ((measurable_position i).comp measurable_rootSample)
  simp only [mem_sites (g.window_history _ _).bounded]
  apply measurableSet_setOfPred.mp
  simp only [history,mem_union,mem_inter_iff,ofPred_or,ofPred_and]
  refine (hm _ (g.window_stadium _)).union ((hm _ (g.window_upperPart _)).inter ?_)
  let r (p : Circle × ℂ) := g.atRadius p.2
  let z (p : Circle × ℂ) := position (rootSample p.1 p.2) i - g.anchor (r p)
  have hr : Measurable r := g.measurable_atRadius.comp measurable_snd
  have hz : Measurable z := ((measurable_position i).comp measurable_rootSample).sub
    (g.continuous_anchor.measurable.comp hr)
  have hl : Measurable (fun p => -(g.span (r p))) :=
    ((measurable_const.sub (hr.mul_const _)).const_mul _).neg
  have hx := Complex.measurable_re.comp hz
  have hy := Complex.measurable_im.comp hz
  have hc : Measurable (fun p => chord (r p) (z p).im) :=
    continuous_sqrt.measurable.comp ((hr.pow_const 2).sub (hy.pow_const 2))
  exact (measurableSet_lt (continuous_abs.measurable.comp hy) hr).inter
    ((measurableSet_lt (hl.sub hc) hx).inter (measurableSet_lt hx (measurable_const.add hc)))

theorem measurable_amount (b : ℝ) : Measurable (g.amount S b) :=
  (g.measurable_gain S b).stronglyMeasurable.integral_prod_left.measurable

variable {S} {M : ℝ}

theorem gain_bound (hs : SiteBound S M) (b : ℝ) (a : Circle) (z : ℂ) :
    |g.gain S b a z| ≤ 2*M := siteGain_abs hs _ _ _

theorem amount_bound (hs : SiteBound S M) (b : ℝ) (z : ℂ) : |g.amount S b z| ≤ 2*M := by
  have hi := norm_integral_le_of_norm_le (μ := orientation)
    (f := fun a => g.gain S b a z) (integrable_const (2*M))
    (.of_forall fun a => by rw [Real.norm_eq_abs]; exact g.gain_bound hs b a z)
  rwa [integral_const,probReal_univ,one_smul,Real.norm_eq_abs] at hi

theorem gain_position (hs : TranslationInvariant S) (b : ℝ) (ω : Circle × ℂ) (i : Site) :
    g.gain S b ω.1 (position ω i) =
      siteGain S (sites ω (g.outerPart b))
        (sites ω (g.history b (g.atRadius (position ω i)))) i := by
  have he : rootSample ω.1 (position ω i) = (ω.1, embed i + ω.2) := by
    simp only [rootSample, position, LinearIsometryEquiv.symm_apply_apply]
  rw [gain,he,siteGain_eq,siteGain_eq,← hs.increment_add i 0,← hs.increment_add i 0 (_ ∪ _),
    Finset.image_union,zero_add,sites_add (g.window_history _ _),sites_add (g.window_outerPart _)]

variable {g} {n : ℕ} {N b e : ℝ}

theorem Track.gain_sum (h : g.Track n N b e) (hs : StripEntropy S M) :
    ∀ᵐ ω ∂law, scoreSum (g.gain S b) (g.area n b e) ω ≤
      cmi S (sites ω (g.upperPart b)) (sites ω (g.stadium b)) (sites ω (g.outerPart b)) := by
  filter_upwards [h.ae_entrance] with ω hi
  let f (i : Site) := g.atRadius (position ω i)
  let A := sites ω (g.area n b e)
  let U := sites ω (g.upperPart b)
  let H (i : Site) := U ∩ sites ω (g.stadium (f i))
  have hu : A ⊆ U := sites_mono (g.window_upperPart b).bounded h.area_upper ω
  have he (i : Site) (hi : i ∈ A) := h.entered ((mem_sites h.window_area.bounded).mp hi)
  simp only [scoreSum,g.gain_position hs.translate,history,
    sites_union (g.window_stadium _).bounded
      ((g.window_upperPart _).inter (g.window_stadium _)).bounded,
    sites_inter (g.window_upperPart _).bounded (g.window_stadium _).bounded]
  have hd := sites_disjoint (g.window_upperPart b) (g.window_outerPart b) (g.disjoint_parts b) ω
  refine Inner.Crown.sparse_chain (H := H) hs.submod hd hi
    (fun i hi' => Finset.insert_subset (hu hi') Finset.inter_subset_left) ?_
  intro i hi' j hj' hij
  have hr : f j ∈ Icc b e := Ioo_subset_Icc_self (he j hj').1
  have hw := (g.window_stadium (f j)).bounded
  refine Finset.insert_subset (Finset.mem_inter.mpr ⟨hu hi',
    (mem_sites hw).mpr ((he i hi').2.2 _ hr hij)⟩) ?_
  exact Finset.inter_subset_inter (Finset.Subset.refl U)
    (sites_mono hw (stadium_mono hij.le (h.space hr)) _)

theorem Track.amount_le_cmi (h : g.Track n N b e) (hs : StripEntropy S M) :
    (∫ z in g.area n b e, g.amount S b z) ≤
      ∫ ω, cmi S (sites ω (g.upperPart b)) (sites ω (g.stadium b))
        (sites ω (g.outerPart b)) ∂law := by
  have hm := g.measurable_gain S b
  have hb := g.gain_bound hs.site b
  have hi := integrable_scoreSum hm hb h.window_area
  have hj := integrable_cmi S (g.window_upperPart b) (g.window_stadium b) (g.window_outerPart b)
  have he := integral_mono_ae hi hj (h.gain_sum hs)
  rw [integral_scoreSum hm hb h.window_area] at he
  exact he

end UniqueCFT.Geometry.Crown.Layout
end
