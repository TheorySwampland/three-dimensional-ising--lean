module

public import UniqueCFT.Entropy.Roll.Portion
public import UniqueCFT.Entropy.Inner.Root

/-! Radial observations in a bounded shell with a different remote
probe at each entering root. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Roll.Guard

open UniqueCFT.Entropy.Sweep.Inner Set Metric MeasureTheory Filter

variable {S : Finset Site → ℝ} {M : ℝ} {A P Q : Set ℂ} {z : ℂ} {V : ℂ → Set ℂ}

/-- The probe is allowed to depend on the physical root. -/
structure Probe (V : ℂ → Set ℂ) : Prop where
  window : ∀ z, Window (V z)
  graph : MeasurableSet {p : ℂ × ℂ | p.2 ∈ V p.1}

theorem constant (hp : Window P) : Probe (fun _ => P) :=
  ⟨fun _ => hp, measurable_snd hp.measurable⟩

theorem disks : Probe (fun z => ball 0 ‖z‖) := by
  refine ⟨fun _ => window_ball _ _, ?_⟩
  simp only [mem_ball, dist_zero_right]
  exact measurableSet_lt measurable_snd.norm measurable_fst.norm

def costAt (S : Finset Site → ℝ) (P : Set ℂ) (a : Circle) (z : ℂ) :=
  siteGain S (sites (rootSample a z) P) (sites (rootSample a z) (ball 0 ‖z‖)) 0

def loss (S : Finset Site → ℝ) (P : Set ℂ) (z : ℂ) : ℝ :=
  ∫ a, costAt S P a z ∂orientation

theorem Probe.measurable_sites (h : Probe V) :
    Measurable (fun p : Circle × ℂ => sites (rootSample p.1 p.2) (V p.2)) := by
  apply measurable_finset_iff.mpr
  intro i
  simp only [mem_sites (h.window _).bounded]
  exact measurableSet_setOfPred.mp
    ((measurable_snd.prodMk ((measurable_position i).comp measurable_rootSample)) h.graph)

theorem Probe.measurable_cost (h : Probe V) (S : Finset Site → ℝ) :
    Measurable (Function.uncurry (fun a z => costAt S (V z) a z)) :=
  measurable_siteGain S h.measurable_sites disks.measurable_sites 0

theorem Probe.measurable_loss (h : Probe V) (S : Finset Site → ℝ) :
    Measurable (fun z => loss S (V z) z) :=
  (h.measurable_cost S).stronglyMeasurable.integral_prod_left.measurable

theorem cost_bound (hm : SiteBound S M) (P : Set ℂ) (a : Circle) (z : ℂ) :
    |costAt S P a z| ≤ 2*M := siteGain_abs hm _ _ _

theorem cost_integrable (hm : SiteBound S M) (hp : Window P) (z : ℂ) :
    Integrable (fun a => costAt S P a z) orientation :=
  Integrable.of_bound (((constant hp).measurable_cost S).comp
    (measurable_id.prodMk measurable_const)).aestronglyMeasurable (2*M)
    (.of_forall fun _ => by rw [Real.norm_eq_abs]; exact cost_bound hm _ _ _)

theorem loss_bound (hm : SiteBound S M) (P : Set ℂ) (z : ℂ) :
    |loss S P z| ≤ 2*M := by
  have hi := norm_integral_le_of_norm_le (μ := orientation)
    (f := fun a => costAt S P a z) (integrable_const (2*M))
    (.of_forall fun a => by rw [Real.norm_eq_abs]; exact cost_bound hm _ _ _)
  rwa [integral_const, probReal_univ, one_smul, Real.norm_eq_abs] at hi

theorem loss_nonneg (h : Submodular S) (hp : Window P) (hz : z ∉ P) :
    0 ≤ loss S P z := by
  apply integral_nonneg
  intro a
  apply siteGain_nonneg h
  rw [mem_sites hp.bounded, position_rootSample, map_zero, map_zero, zero_add]
  exact hz

theorem loss_le (h : Submodular S) (hm : SiteBound S M) (hp : Window P) (hq : Window Q)
    (hz : z ∉ Q) (he : P ⊆ ball 0 ‖z‖ ∪ Q) : loss S P z ≤ loss S Q z := by
  apply integral_mono (cost_integrable hm hp z) (cost_integrable hm hq z)
  intro a
  simp only [costAt, siteGain_eq]
  apply sub_le_sub le_rfl
  apply h.increment_antitone
  · apply Finset.union_subset Finset.subset_union_left
    have hx := sites_mono ((window_ball _ _).union hq).bounded he (rootSample a z)
    rwa [sites_union isBounded_ball hq.bounded] at hx
  simp only [Finset.mem_union, mem_sites isBounded_ball, mem_sites hq.bounded,
    position_rootSample, map_zero, zero_add, mem_ball, dist_zero_right, lt_self_iff_false,
    false_or, hz, not_false_eq_true]

theorem cost_position (hs : TranslationInvariant S) (hp : Window P)
    (ω : Circle × ℂ) (i : Site) :
    costAt S P ω.1 (position ω i) =
      siteGain S (sites ω P) (sites ω (ball 0 ‖position ω i‖)) i := by
  have he : rootSample ω.1 (position ω i) = (ω.1, embed i + ω.2) := by
    simp only [rootSample, position, LinearIsometryEquiv.symm_apply_apply]
  rw [costAt, he, siteGain_eq, siteGain_eq, ← hs.increment_add i 0,
    ← hs.increment_add i 0 (_ ∪ _), Finset.image_union, zero_add,
    sites_add (window_ball _ _), sites_add hp]

def sample (S : Finset Site → ℝ) (V : ℂ → Set ℂ) (A : Set ℂ) (ω : Circle × ℂ) :=
  ∑ i ∈ sites ω A, siteGain S (sites ω (V (position ω i)))
    (sites ω (ball 0 ‖position ω i‖)) i

theorem Probe.average (h : Probe V) (ht : TranslationInvariant S) (hm : SiteBound S M)
    (ha : Window A) :
    Integrable (sample S V A) law ∧
      (∫ ω, sample S V A ω ∂law) = ∫ z in A, loss S (V z) z := by
  have he : sample S V A = scoreSum (fun a z => costAt S (V z) a z) A := by
    funext ω
    exact Finset.sum_congr rfl fun i _ => (cost_position ht (h.window _) ω i).symm
  rw [he]
  exact ⟨integrable_scoreSum (h.measurable_cost S) (fun a z => cost_bound hm _ a z) ha,
    integral_scoreSum (h.measurable_cost S) (fun a z => cost_bound hm _ a z) ha⟩

end UniqueCFT.Entropy.Sweep.Roll.Guard
end
