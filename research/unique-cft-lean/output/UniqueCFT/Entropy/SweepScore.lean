module

public import UniqueCFT.Entropy.SweepRoot

/-! Averaging rooted entropy scores over a window. The outward normal may
be an arbitrary measurable function of the Euclidean position. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep

open MeasureTheory Set Filter
variable {S : Finset Site → ℝ} {b : ℝ} {A : Set ℂ} {n : ℂ → Circle}

/-- A score evaluated at every sampled point of a window. -/
def scoreSum (g : Circle → ℂ → ℝ) (A : Set ℂ) (ω : Circle × ℂ) : ℝ :=
  ∑ i ∈ sites ω A, g ω.1 (position ω i)

theorem measurable_scoreSum {g : Circle → ℂ → ℝ}
    (hg : Measurable (Function.uncurry g)) (ha : Window A) :
    Measurable (scoreSum g A) := by
  let f (i : Site) (ω : Circle × ℂ) := g ω.1 (position ω i)
  have h1 (i : Site) : Measurable (f i) := by
    have hm := hg.comp (measurable_fst.prodMk (measurable_position i))
    simpa only [Function.comp_def, Function.uncurry] using! hm
  have h2 : Measurable (fun p : (Circle × ℂ) × Finset Site => ∑ i ∈ p.2, f i p.1) :=
    measurable_from_prod_countable_left (fun s => Finset.measurable_fun_sum s (fun i _ => h1 i))
  exact h2.comp (measurable_id.prodMk (measurable_sites ha))

theorem integrable_scoreSum {g : Circle → ℂ → ℝ} (hg : Measurable (Function.uncurry g))
    (hb : ∀ a x, |g a x| ≤ b) (ha : Window A) : Integrable (scoreSum g A) law := by
  apply (integrable_sites (fun t => t.card * b) ha).mono'
    (measurable_scoreSum hg ha).aestronglyMeasurable
  filter_upwards with ω
  apply (norm_sum_le _ _).trans
  rw [← nsmul_eq_mul, ← Finset.sum_const]
  exact Finset.sum_le_sum (fun i _ => by rw [Real.norm_eq_abs]; exact hb _ _)

/-- The joint mean of the sum equals the plane integral of the
orientation-averaged score. -/
theorem integral_scoreSum {g : Circle → ℂ → ℝ} (hg : Measurable (Function.uncurry g))
    (hb : ∀ a x, |g a x| ≤ b) (ha : Window A) :
    (∫ ω, scoreSum g A ω ∂law) = ∫ x in A, ∫ a, g a x ∂orientation ∂volume := by
  have : IsFiniteMeasure (volume.restrict A) :=
    isFiniteMeasure_restrict.mpr ha.bounded.measure_lt_top.ne
  have hi : Integrable (Function.uncurry g) (orientation.prod (volume.restrict A)) :=
    Integrable.of_bound hg.aestronglyMeasurable b
      (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hb _ _)
  rw [law, integral_prod _ (integrable_scoreSum hg hb ha), ← integral_integral_swap hi]
  apply integral_congr_ae
  filter_upwards with a
  have hm := hg.comp (show Measurable (fun x : ℂ => (a,x)) from
    measurable_const.prodMk measurable_id)
  simp only [Function.comp_def, Function.uncurry] at hm
  have hf : IntegrableOn (g a) A := Integrable.of_bound hm.aestronglyMeasurable b
    (Eventually.of_forall fun _ => by rw [Real.norm_eq_abs]; exact hb _ _)
  exact integral_cell_sum_sites a ha hf

/-- The rooted increment at a site in the original indexing of its sample. -/
def shiftedSites (r : ℝ) (n : ℂ → Circle) (ω : Circle × ℂ) (i : Site) : Finset Site :=
  (tangentSites ω.1 (n (position ω i)) r).image (fun j => j + i)

theorem mem_shiftedSites (r : ℝ) (n : ℂ → Circle) (ω : Circle × ℂ) (i j : Site) :
    j ∈ shiftedSites r n ω i ↔ j - i ∈ tangentSites ω.1 (n (position ω i)) r := by
  rw [shiftedSites, Finset.mem_image]
  constructor
  · rintro ⟨k,hk,rfl⟩
    rwa [add_sub_cancel_right]
  · exact fun h => ⟨_,h,sub_add_cancel j i⟩

theorem notMem_shiftedSites (r : ℝ) (n : ℂ → Circle) (ω : Circle × ℂ) (i : Site) :
    i ∉ shiftedSites r n ω i := by
  rw [mem_shiftedSites, sub_self]
  exact zero_notMem_tangentSites _ _ _

/-- Sum of tangent-disk conditional increments over the newly swept sites. -/
def rootSum (S : Finset Site → ℝ) (r : ℝ) (n : ℂ → Circle) (A : Set ℂ)
    (ω : Circle × ℂ) : ℝ :=
  scoreSum (fun a x => root S r a (n x)) A ω

theorem rootSum_eq (hs : TranslationInvariant S) (r : ℝ) (n : ℂ → Circle)
    (A : Set ℂ) (ω : Circle × ℂ) :
    rootSum S r n A ω = ∑ i ∈ sites ω A, increment S i (shiftedSites r n ω i) := by
  apply Finset.sum_congr rfl
  intro i _
  simpa only [root, shiftedSites, zero_add] using
    (hs.increment_add i 0 (tangentSites ω.1 (n (position ω i)) r)).symm

private theorem measurable_normal (S : Finset Site → ℝ) (r : ℝ) (hn : Measurable n) :
    Measurable (Function.uncurry fun a x => root S r a (n x)) := by
  have hm := (measurable_root S r).comp (measurable_fst.prodMk (hn.comp measurable_snd))
  simpa only [Function.comp_def, Function.uncurry] using! hm

theorem integrable_rootSum (hb : SiteBound S b) (r : ℝ) (hn : Measurable n) (ha : Window A) :
    Integrable (rootSum S r n A) law :=
  integrable_scoreSum (measurable_normal S r hn) (fun a x => root_abs_le hb r a (n x)) ha

/-- A rooted sum with constant test radius has mean equal to the area
times the same rooted increment, regardless of the choice of normal. -/
theorem integral_rootSum (hb : SiteBound S b) (r : ℝ) (hn : Measurable n) (ha : Window A) :
    (∫ ω, rootSum S r n A ω ∂law) = volume.real A * rootMean S r := by
  unfold rootSum
  rw [integral_scoreSum (measurable_normal S r hn) (fun a x => root_abs_le hb r a (n x)) ha]
  simp only [integral_root, setIntegral_const, smul_eq_mul]

end UniqueCFT.Entropy.Sweep
end
