module

public import UniqueCFT.Entropy.Inner.Saturation.Scale
import Mathlib.Tactic.Linarith

/-! Countably many small radius intervals for the interior tests. No
measurable choice of the maximizing probe, and no bound uniform over the
family of probes, is needed. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Saturation

open MeasureTheory Set Filter Metric
open scoped Topology

variable {ι : Type*} {P : ι → Set ℂ} {S : Finset Site → ℝ} {N ε : ℕ → ℝ}
    {m : ℕ → ℝ → ℂ → ℝ} {c a b : ℝ} {ρ : Measure ℝ} {T : ℝ → ℝ}

theorem scaledWing_open (a b : ℝ) :
    IsOpen {p : ℝ × ℂ | p.2 ∈ openWing p.1 (a*p.1) (b*p.1)} := by
  have hc : Continuous (fun p : ℝ × ℂ => chord p.1 p.2.im) :=
    Real.continuous_sqrt.comp
      ((continuous_fst.pow 2).sub ((Complex.continuous_im.comp continuous_snd).pow 2))
  have hx := Complex.continuous_re.comp (continuous_snd (X := ℝ))
  have hy := Complex.continuous_im.comp (continuous_snd (X := ℝ))
  have ht : IsOpen {p : ℝ × ℂ | p.2 ∈ tube p.1 (a*p.1) (b*p.1)} :=
    (isOpen_lt hy.abs continuous_fst).inter
      ((isOpen_lt ((continuous_const.mul continuous_fst).sub hc) hx).inter
        (isOpen_lt hx ((continuous_const.mul continuous_fst).add hc)))
  have he : {p : ℝ × ℂ | p.2 ∈ openWing p.1 (a*p.1) (b*p.1)} =
      {p : ℝ × ℂ | p.2 ∈ tube p.1 (a*p.1) (b*p.1)} ∩ {p | p.1 < ‖p.2‖} := by
    ext
    simp only [mem_ofPred_eq,openWing,mem_inter_iff,Set.mem_sdiff,mem_closedBall,
      dist_zero_right,not_le]
  rw [he]
  exact ht.inter (isOpen_lt continuous_fst continuous_snd.norm)

theorem isOpen_probe_domain (A : Set ℂ) (a b : ℝ) :
    IsOpen {r : ℝ | closure A ⊆ openWing r (a*r) (b*r)} := by
  apply isOpen_iff_mem_nhds.mpr
  intro r hr
  have hA := (window_openWing r (a*r) (b*r)).bounded.subset
    (show closure A ⊆ openWing r (a*r) (b*r) from hr)
  obtain ⟨U,V,hu,_,hr',hv,h⟩ := generalized_tube_lemma (isCompact_singleton (x := r))
    (hA.isCompact_closure.of_isClosed_subset isClosed_closure subset_closure)
    (scaledWing_open a b) (by
      rintro ⟨s,z⟩ ⟨hs,hz⟩
      change s = r at hs
      subst s
      exact hr hz)
  filter_upwards [hu.mem_nhds (hr' (mem_singleton _))] with s hs
  exact fun z hz => h (show (s,z) ∈ U ×ˢ V from ⟨hs,hv hz⟩)

theorem leftArm_open (A : Set ℂ) (b : ℝ) :
    IsOpen {r : ℝ | closure A ⊆ leftArm r (b*r)} := by
  simpa only [leftArm,neg_mul,zero_mul] using isOpen_probe_domain A (-b) 0

theorem rightArm_open (A : Set ℂ) (a : ℝ) :
    IsOpen {r : ℝ | closure A ⊆ rightArm r (a*r)} := by
  simpa only [rightArm,zero_mul] using isOpen_probe_domain A 0 a

theorem probe_interval {A : Set ℂ} {r : ℝ} (hr : 0 < r)
    (hi : closure A ⊆ leftArm r (b*r)) :
    ∃ l R : ℚ, 0 < (l : ℝ) ∧ r ∈ Ico (l : ℝ) (R : ℝ) ∧
      ∀ t ∈ Icc (l : ℝ) (R : ℝ), closure A ⊆ leftArm t (b*t) := by
  obtain ⟨x,y,hxy,hsub⟩ := mem_nhds_iff_exists_Ioo_subset.mp
    ((leftArm_open A b).mem_nhds hi)
  obtain ⟨l,hl,hl'⟩ := exists_rat_btwn (max_lt hxy.1 hr)
  obtain ⟨R,hR,hR'⟩ := exists_rat_btwn hxy.2
  refine ⟨l,R,(lt_of_le_of_lt (le_max_right _ _) hl),⟨hl'.le,hR⟩,?_⟩
  intro t ht
  exact hsub ⟨(lt_of_le_of_lt (le_max_left _ _) hl).trans_le ht.1, ht.2.trans_lt hR'⟩

/-- The endpoint condition at a fixed radius. Each strict lower test
is detected by one physical window strictly inside the open left arm. -/
def InteriorLower (ρ : Measure ℝ) (S : Finset Site → ℝ) (N : ℕ → ℝ)
    (a b : ℝ) (P : ι → Set ℂ) (T : ℝ → ℝ) : Prop :=
  ∀ᵐ r ∂ρ, ∀ y, 0 < y → y < T r →
    ∃ i, closure (P i) ⊆ leftArm r (b*r) ∧ ∀ᶠ j in atTop, y < probeGain S N a (P i) j r

/-- Only fixed right endpoints of admissible intervals are tested. -/
def EndpointBound (S : Finset Site → ℝ) (N : ℕ → ℝ) (a b : ℝ) (P : ι → Set ℂ) : Prop :=
  ∀ i r, 0 < r → closure (P i) ⊆ leftArm r (b*r) → ∃ C : ℝ, ∀ᶠ j in atTop,
    probeInfo S (magnify (N j) (P i)) (N j*r) (a*(N j*r)) ≤ C

/-- The countable probe lower bound, against any absolutely continuous
positive-radius measure. In particular this covers a clipped target on
an arbitrary compact segment or against a log-radius probability. -/
theorem InteriorLower.transfer [Countable ι] (h : InteriorLower ρ S N a b P T)
    (hρ : ρ ≪ volume) (hr : ∀ᵐ r ∂ρ, 0 < r) (ht : Integrable T ρ)
    (hS : Submodular S) (h₀ : S ∅ = 0) (hb : SiteBound S c)
    (hP : ∀ i, Window (P i)) (ha : 0 ≤ a) (hu : 0 ≤ b)
    (hN : Tendsto N atTop atTop) (hpos : ∀ j, 0 < N j)
    (hm : ∀ j, Mask (m j) (ε j)) (hε : ∀ j, 0 ≤ ε j) (he : Tendsto ε atTop (𝓝 0))
    (hbound : EndpointBound S N a b P) :
    Tendsto (fun j => ∫ r, max (T r - maskedContact S N m a b j r) 0 ∂ρ) atTop (𝓝 0) := by
  let V := {q : ι × ℚ × ℚ | 0 < (q.2.1 : ℝ) ∧ (q.2.1 : ℝ) ≤ q.2.2 ∧
    ∀ r ∈ Icc (q.2.1 : ℝ) (q.2.2 : ℝ), closure (P q.1) ⊆ leftArm r (b*r)}
  let U (q : ↥V) := Ico (q.val.2.1 : ℝ) (q.val.2.2 : ℝ)
  let A (q : ↥V) := probeGain S N a (P q.val.1)
  have hloss (q : ↥V) : LocalLoss volume (U q) (A q) (maskedContact S N m a b) := by
    obtain ⟨hl,hR,hq⟩ := q.property
    exact localLoss hS h₀ hb (hP _) ha hu hl hR hq hN hm hε he
      (hbound _ _ (hl.trans_le hR) (hq _ ⟨hR,le_rfl⟩))
  have hread : Reads ρ T U A := by
    filter_upwards [h,hr] with r h hr
    intro y hy hyt
    obtain ⟨i,hi,hgi⟩ := h y hy hyt
    obtain ⟨l,R,hl,hR,hi'⟩ := probe_interval hr hi
    exact ⟨⟨(i,l,R),hl,hR.1.trans hR.2.le,hi'⟩,hR,hgi⟩
  refine tendsto_of_probes hρ hloss hread ?_
    (fun j => (measurable_maskedContact S N a b (hm j)).aestronglyMeasurable) ht
  intro j
  filter_upwards [hr] with r hr
  have hp := mul_nonneg (hpos j).le hr.le
  exact weightedContact_nonneg hS (mul_nonneg hu hp) (mul_nonneg ha hp) ((hm j).nonneg _) _

end UniqueCFT.Entropy.Sweep.Inner.Saturation
end
