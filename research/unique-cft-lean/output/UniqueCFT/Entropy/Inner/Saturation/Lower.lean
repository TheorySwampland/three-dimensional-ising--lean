module

public import UniqueCFT.Entropy.Inner.Saturation.Clip
import Mathlib.Order.Filter.ENNReal
import Mathlib.Tactic.Linarith

/-! From one-sided truncated convergence to simultaneous tests of an
arbitrary countable length table. The target is allowed to take +∞. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Saturation

open MeasureTheory Set Filter
open scoped Topology ENNReal

/-- One-sided transfer of the finite arms. The two leading indices of
the observed profile are the lattice index and the point of integration. -/
structure LowerContact {X : Type*} [MeasurableSpace X] (μ : Measure X)
    (D : X → ℝ → ℝ → ℝ≥0∞) (d : ℕ → X → ℝ → ℝ → ℝ) : Prop where
  target : ∀ a b, 0 < a → 0 < b → AEMeasurable (fun x => D x a b) μ
  measured : ∀ j a b, 0 < a → 0 < b → AEMeasurable (fun x => d j x a b) μ
  nonneg : ∀ j a b, 0 < a → 0 < b → ∀ᵐ x ∂μ, 0 ≤ d j x a b
  lower : ∀ a b M, 0 < a → 0 < b → 0 ≤ M →
    Tendsto (fun j => ∫ x, max (clip M (D x a b) - d j x a b) 0 ∂μ) atTop (𝓝 0)

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {D : X → ℝ → ℝ → ℝ≥0∞} {d : ℕ → X → ℝ → ℝ → ℝ}

theorem LowerContact.comp (h : LowerContact μ D d) {φ : ℕ → ℕ} (hφ : Tendsto φ atTop atTop) :
    LowerContact μ D (fun j => d (φ j)) :=
  ⟨h.target,fun j => h.measured (φ j),fun j => h.nonneg (φ j),
    fun a b M ha hb hM => (h.lower a b M ha hb hM).comp hφ⟩

theorem LowerContact.integrable [IsFiniteMeasure μ] (h : LowerContact μ D d)
    (j : ℕ) {a b M : ℝ} (ha : 0 < a) (hb : 0 < b) (hM : 0 ≤ M) :
    Integrable (fun x => max (clip M (D x a b) - d j x a b) 0) μ := by
  have ht := integrable_clip (h.target a b ha hb) hM
  apply Integrable.of_bound
    (((ht.aemeasurable.sub (h.measured j a b ha hb)).max aemeasurable_const).aestronglyMeasurable)
    M
  filter_upwards [h.nonneg j a b ha hb] with x hx
  rw [Real.norm_eq_abs,abs_of_nonneg (le_max_right _ _)]
  exact max_le ((sub_le_self _ hx).trans (clip_le hM _)) hM

theorem le_liminf_of_clips {x : ℝ≥0∞} {f : ℕ → ℝ}
    (h : ∀ k : ℕ, Tendsto (fun j => max (clip k x - f j) 0) atTop (𝓝 0)) :
    x ≤ liminf (fun j => ENNReal.ofReal (f j)) atTop := by
  apply le_of_forall_lt_imp_le_of_dense
  intro y hy
  have hn := ne_top_of_lt hy
  obtain ⟨k,hk⟩ := exists_nat_gt y.toReal
  have ht : y < ENNReal.ofReal (clip k x) := by
    rw [ofReal_clip]
    exact lt_min hy ((ENNReal.lt_ofReal_iff_toReal_lt hn).mpr hk)
  have hc := (ENNReal.lt_ofReal_iff_toReal_lt hn).mp ht
  refine le_liminf_of_le (h := ?_)
  filter_upwards [(h k).eventually (gt_mem_nhds (sub_pos.mpr hc))] with j hj
  have hlt := (le_max_left _ _).trans_lt hj
  exact (ENNReal.ofReal_toReal hn).symm.trans_le (ENNReal.ofReal_le_ofReal (by linarith))

theorem LowerContact.extract_table [IsFiniteMeasure μ] (h : LowerContact μ D d)
    {ι : Type*} [Countable ι] {a b : ι → ℝ} (ha : ∀ i, 0 < a i) (hb : ∀ i, 0 < b i) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ, ∀ i,
      D x (a i) (b i) ≤ liminf (fun j => ENNReal.ofReal (d (φ j) x (a i) (b i))) atTop := by
  let f (p : ι × ℕ) (j : ℕ) (x : X) :=
    max (clip p.2 (D x (a p.1) (b p.1)) - d j x (a p.1) (b p.1)) 0
  obtain ⟨φ,hφ,hx⟩ := extract (μ := μ) (f := f)
    (fun p => .of_forall fun j => h.integrable j (ha p.1) (hb p.1) (Nat.cast_nonneg _))
    (fun _ _ _ => le_max_right _ _)
    (fun p => h.lower _ _ _ (ha p.1) (hb p.1) (Nat.cast_nonneg _))
  refine ⟨φ,hφ,?_⟩
  filter_upwards [hx] with x hx
  exact fun i => le_liminf_of_clips fun k => hx (i,k)

end UniqueCFT.Entropy.Sweep.Inner.Saturation
end
