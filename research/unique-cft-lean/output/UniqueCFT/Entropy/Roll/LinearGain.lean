module

public import UniqueCFT.Entropy.Roll.LinearWindow
public import UniqueCFT.Entropy.Roll.Root
public import UniqueCFT.Entropy.Inner.Crown.SweepOrder
public import UniqueCFT.Geometry.Roll.LinearHistory
import UniqueCFT.Entropy.Inner.Crown.Average

/-! A sparse chain along the real lattice sweep. Each selected site
is charged with the full past, including unselected entrants. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Geometry.Roll.Linear

open Set Real MeasureTheory Metric UniqueCFT.Entropy UniqueCFT.Entropy.Sweep Inner
open UniqueCFT.Entropy.Sweep.Roll.Guard

variable {R κ h η M : ℝ} {W : Set ℂ} {S : Finset Site → ℝ}

def gain (S : Finset Site → ℝ) (R κ : ℝ) (W : Set ℂ) (a : Circle) (z : ℂ) :=
  siteGain S (sites (rootSample a z) W)
    (sites (rootSample a z) (swept R κ (clock R κ z))) 0

def amount (S : Finset Site → ℝ) (R κ : ℝ) (W : Set ℂ) (z : ℂ) :=
  ∫ a, gain S R κ W a z ∂orientation

theorem measurable_gain (S : Finset Site → ℝ) (R : ℝ) (hk : 0 ≤ κ) (hw : Window W) :
    Measurable (Function.uncurry (gain S R κ W)) := by
  have he : Probe (fun z => swept R κ (clock R κ z)) :=
    ⟨fun _ => window_swept R hk _,
      (((clock_continuous R κ).measurable.comp measurable_fst).prodMk measurable_snd)
        (graph_measurable R κ)⟩
  exact measurable_siteGain S (constant hw).measurable_sites he.measurable_sites 0

theorem measurable_amount (S : Finset Site → ℝ) (R : ℝ) (hk : 0 ≤ κ) (hw : Window W) :
    Measurable (amount S R κ W) :=
  (measurable_gain S R hk hw).stronglyMeasurable.integral_prod_left.measurable

theorem gain_bound (hs : SiteBound S M) (R κ : ℝ) (W : Set ℂ) (a : Circle) (z : ℂ) :
    |gain S R κ W a z| ≤ 2*M := siteGain_abs hs _ _ _

theorem amount_bound (hs : SiteBound S M) (R κ : ℝ) (W : Set ℂ) (z : ℂ) :
    |amount S R κ W z| ≤ 2*M := by
  have hi := norm_integral_le_of_norm_le (μ := orientation)
    (f := fun a => gain S R κ W a z) (integrable_const (2*M))
    (.of_forall fun a => by rw [Real.norm_eq_abs]; exact gain_bound hs R κ W a z)
  rwa [integral_const,probReal_univ,one_smul,Real.norm_eq_abs] at hi

theorem gain_position (hs : TranslationInvariant S) (R : ℝ) (hk : 0 ≤ κ) (hw : Window W)
    (ω : Circle × ℂ) (i : Site) : gain S R κ W ω.1 (position ω i) =
      siteGain S (sites ω W) (sites ω (swept R κ (clock R κ (position ω i)))) i := by
  have he : rootSample ω.1 (position ω i) = (ω.1, embed i + ω.2) := by
    simp only [rootSample,position,LinearIsometryEquiv.symm_apply_apply]
  rw [gain,he,siteGain_eq,siteGain_eq,← hs.increment_add i 0,← hs.increment_add i 0 (_ ∪ _),
    Finset.image_union,zero_add,sites_add (window_swept R hk _),sites_add hw]

namespace Run

variable (g : Run R κ h)
include g

theorem gain_sum (hs : StripEntropy S M) (hη : 0 < η)
    (hw : Window W) (hd : Disjoint (swept R κ h \ closedBall 0 R) W) :
    ∀ᵐ ω ∂law, scoreSum (gain S R κ W) (region R κ h η) ω ≤
      cmi S (sites ω (wing R κ h)) (sites ω (ball 0 R)) (sites ω W) := by
  filter_upwards [g.ae_entrance hη,g.ae_wing hw hd] with ω hi hd'
  let f (i : Site) := clock R κ (position ω i)
  let A := sites ω (region R κ h η)
  let U := sites ω (wing R κ h)
  let H (i : Site) := U ∩ sites ω (swept R κ (f i))
  have hb := window_wing R g.slope.1.le h
  have hu : A ⊆ U := sites_mono hb.bounded (g.region_wing hη) ω
  have he (i : Site) (hi : i ∈ A) := g.marked hη ((mem_sites (g.window_region hη).bounded).mp hi)
  have hh (i : Site) (hi : i ∈ A) :
      gain S R κ W ω.1 (position ω i) = siteGain S (sites ω W) (sites ω (ball 0 R) ∪ H i) i := by
    have ht := window_swept R g.slope.1.le (f i)
    rw [gain_position hs.translate R g.slope.1.le hw]
    unfold H U
    rw [← sites_inter hb.bounded ht.bounded,← sites_union isBounded_ball (hb.inter ht).bounded,
      history_eq (Ioo_subset_Icc_self (he i hi).1)]
  rw [scoreSum,Finset.sum_congr (rfl : A = A) hh]
  refine Inner.Crown.sparse_chain (H := H) hs.submod hd' hi
    (fun i hi' => Finset.insert_subset (hu hi') Finset.inter_subset_left) ?_
  intro i hi' j hj' hij
  have hr : f j ∈ Icc 0 h := Ioo_subset_Icc_self (he j hj').1
  have ht := (window_swept R g.slope.1.le (f j)).bounded
  refine Finset.insert_subset (Finset.mem_inter.mpr ⟨hu hi',
    (mem_sites ht).mpr ((he i hi').2.2 _ hr hij)⟩) ?_
  exact Finset.inter_subset_inter (Finset.Subset.refl U)
    (sites_mono ht (monotone R κ hij.le) _)

theorem amount_le_cmi (hs : StripEntropy S M) (hη : 0 < η)
    (hw : Window W) (hd : Disjoint (swept R κ h \ closedBall 0 R) W) :
    (∫ z in region R κ h η, amount S R κ W z) ≤
      ∫ ω, cmi S (sites ω (wing R κ h)) (sites ω (ball 0 R)) (sites ω W) ∂law := by
  have hm := measurable_gain S R g.slope.1.le hw
  have hb := gain_bound hs.site R κ W
  have hi := integrable_scoreSum hm hb (g.window_region hη)
  have hj := Geometry.Crown.Layout.integrable_cmi S (window_wing R g.slope.1.le h)
    (window_ball 0 R) hw
  have he := integral_mono_ae hi hj (g.gain_sum hs hη hw hd)
  rw [integral_scoreSum hm hb (g.window_region hη)] at he
  exact he

end Run
end UniqueCFT.Geometry.Roll.Linear
end
