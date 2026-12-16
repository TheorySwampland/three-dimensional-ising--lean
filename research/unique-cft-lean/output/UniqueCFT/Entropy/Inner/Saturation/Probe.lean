module

public import UniqueCFT.Entropy.Inner.Saturation.Diagonal
import Mathlib.Tactic.Linarith

/-! Lower transfer from local probes. The continuous probe values do not
need to be measurable individually. Only the target and the lattice
errors occur under integrals. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Saturation

open MeasureTheory Set Filter
open scoped Topology

variable {X ι : Type*} [MeasurableSpace X] {μ ν : Measure X}
    {d B : ℕ → X → ℝ} {T : X → ℝ} {V : Set X}

/-- Loss of an individual probe against the retained contact. -/
structure LocalLoss (μ : Measure X) (V : Set X) (B d : ℕ → X → ℝ) : Prop where
  measurable : MeasurableSet V
  integrable : ∀ᶠ n in atTop, IntegrableOn (fun x => max (B n x - d n x) 0) V μ
  tendsto : Tendsto (fun n => ∫ x in V, max (B n x - d n x) 0 ∂μ) atTop (𝓝 0)

theorem LocalLoss.comp (h : LocalLoss μ V B d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    LocalLoss μ V (fun n => B (φ n)) (fun n => d (φ n)) :=
  ⟨h.measurable, hφ.eventually h.integrable, h.tendsto.comp hφ⟩

/-- Each positive strict lower test is eventually passed by a single probe
in its own domain. Countability of the probes matters only for extraction. -/
def Reads (ν : Measure X) (T : X → ℝ) (U : ι → Set X) (A : ι → ℕ → X → ℝ) : Prop :=
  ∀ᵐ x ∂ν, ∀ y, 0 < y → y < T x → ∃ i, x ∈ U i ∧ ∀ᶠ n in atTop, y < A i n x

variable {U : ι → Set X} {A : ι → ℕ → X → ℝ}

theorem Reads.comp (h : Reads ν T U A) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    Reads ν T U (fun i n => A i (φ n)) := by
  filter_upwards [h] with x hx
  intro y hy hyt
  obtain ⟨i,hi,ht⟩ := hx y hy hyt
  exact ⟨i,hi,hφ.eventually ht⟩

theorem Reads.mono {T' : X → ℝ} (h : Reads ν T U A) (hle : T' ≤ᵐ[ν] T) :
    Reads ν T' U A := by
  filter_upwards [h,hle] with x hx hx'
  exact fun y hy hyt => hx y hy (hyt.trans_le hx')

theorem gap_tendsto_of_lower {t : ℝ} {f : ℕ → ℝ} (hn : ∀ᶠ j in atTop, 0 ≤ f j)
    (hl : ∀ y, 0 < y → y < t → ∀ᶠ j in atTop, y < f j) :
    Tendsto (fun j => max (t - f j) 0) atTop (𝓝 0) := by
  refine tendsto_order.mpr ⟨fun z hz => .of_forall fun _ => hz.trans_le (le_max_right _ _), ?_⟩
  intro ε hε
  by_cases ht : t < ε
  · filter_upwards [hn] with j hj
    exact max_lt ((sub_le_self _ hj).trans_lt ht) hε
  have hy : 0 < t - ε / 2 := by linarith
  filter_upwards [hl _ hy (by linarith)] with j hj
  exact max_lt (by linarith) hε

/-- The same extraction works after restricting to a compact radius
interval, or changing to any absolutely continuous measure. -/
theorem extract_probes [Countable ι] (hac : ν ≪ μ)
    (hloss : ∀ i, LocalLoss μ (U i) (A i) d) (hread : Reads ν T U A)
    (hd : ∀ n, 0 ≤ᵐ[ν] d n) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂ν,
      Tendsto (fun j => max (T x - d (φ j) x) 0) atTop (𝓝 0) := by
  obtain ⟨φ,hφ,hx⟩ := extract_on (f := fun i j x => max (A i j x - d j x) 0)
    (fun i => (hloss i).measurable) (fun i => (hloss i).integrable)
    (fun _ _ _ => le_max_right _ _) (fun i => (hloss i).tendsto)
  refine ⟨φ,hφ,?_⟩
  filter_upwards [hac.ae_le hx,hread,ae_all_iff.mpr hd] with x hx hread hd
  apply gap_tendsto_of_lower (.of_forall fun j => hd (φ j))
  intro y hy hyt
  obtain ⟨z,hyz,hzt⟩ := exists_between hyt
  obtain ⟨i,hi,hzi⟩ := hread z (hy.trans hyz) hzt
  filter_upwards [hφ.tendsto_atTop.eventually hzi,
    (hx i hi).eventually (gt_mem_nhds (sub_pos.mpr hyz))] with j hj hj'
  have h := (le_max_left _ _).trans_lt hj'
  linarith only [hj,h]

/-- Positive-part transfer on a local radius interval. One may take
`T x = min (D x) M` without requiring integrability of the uncut target. -/
theorem tendsto_of_probes [Countable ι] (hac : ν ≪ μ)
    (hloss : ∀ i, LocalLoss μ (U i) (A i) d) (hread : Reads ν T U A)
    (hd : ∀ n, 0 ≤ᵐ[ν] d n) (hm : ∀ n, AEStronglyMeasurable (d n) ν)
    (ht : Integrable T ν) :
    Tendsto (fun n => ∫ x, max (T x - d n x) 0 ∂ν) atTop (𝓝 0) := by
  apply tendsto_of_subseq_tendsto
  intro ψ hψ
  obtain ⟨φ,_,hx⟩ := extract_probes hac (fun i => (hloss i).comp hψ)
    (hread.comp hψ) (fun j => hd (ψ j))
  refine ⟨φ,?_⟩
  suffices h : Tendsto (fun j => ∫ x, max (T x - d (ψ (φ j)) x) 0 ∂ν) atTop
      (𝓝 (∫ _ : X, (0 : ℝ) ∂ν)) by simpa only [integral_zero] using h
  apply tendsto_integral_of_dominated_convergence (fun x => |T x|) _ ht.abs _ hx
  · intro j
    exact ((ht.aemeasurable.sub (hm (ψ (φ j))).aemeasurable).max aemeasurable_const).aestronglyMeasurable
  · intro j
    filter_upwards [hd (ψ (φ j))] with x hx
    rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
    exact max_le ((sub_le_self _ hx).trans (le_abs_self _)) (abs_nonneg _)

end UniqueCFT.Entropy.Sweep.Inner.Saturation
end
