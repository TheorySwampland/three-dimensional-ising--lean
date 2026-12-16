module

public import UniqueCFT.Entropy.Inner.Saturation.Lower
import Mathlib.Order.Filter.ENNReal

/-! Fatou's inequality for the masked contact budget. Only countably many
finite arms are tested before the extraction. No finiteness or arm law is
required of the target. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Sweep.Inner.Saturation

open MeasureTheory Filter
open scoped Topology ENNReal

abbrev PositiveLength := {q : ℚ // 0 < q}

def length (q : PositiveLength) : ℝ := q.val

theorem length_pos (q : PositiveLength) : 0 < length q := by
  unfold length
  exact_mod_cast q.property

/-- An extended slope tested at rational arms. The shorter length avoids
using symmetry before both contacts are known finite. -/
def contactSlope (D : ℝ → ℝ → ℝ≥0∞) : ℝ≥0∞ :=
  ⨆ p : PositiveLength, ⨆ q : PositiveLength,
    D (length p) (length q) / ENNReal.ofReal (min (length p) (length q))

theorem le_contactSlope (D : ℝ → ℝ → ℝ≥0∞) (p q : PositiveLength) :
    D (length p) (length q) ≤
      ENNReal.ofReal (min (length p) (length q)) * contactSlope D := by
  rw [← ENNReal.div_le_iff' (ENNReal.ofReal_pos.mpr
    (lt_min (length_pos p) (length_pos q))).ne' ENNReal.ofReal_ne_top]
  exact le_iSup_of_le p (le_iSup_of_le q le_rfl)

/-- Finiteness recovers the real short-arm estimate at every real
length, without continuity of the target in either arm. -/
theorem contactSlope_bound {D : ℝ → ℝ → ℝ≥0∞} (hs : contactSlope D ≠ ⊤)
    (hm : ∀ a b a' b', 0 < a → 0 < b → a ≤ a' → b ≤ b' → D a b ≤ D a' b')
    {a b : ℝ} (ha : 0 < a) (hb : 0 < b) :
    D a b ≤ ENNReal.ofReal (min a b * (contactSlope D).toReal) := by
  have ht : Tendsto (fun t : ℝ => ENNReal.ofReal ((min a b + t) * (contactSlope D).toReal))
      (𝓝[>] 0) (𝓝 (ENNReal.ofReal (min a b * (contactSlope D).toReal))) := by
    simpa only [add_zero] using ENNReal.tendsto_ofReal
      ((show Tendsto (fun t : ℝ => t) (𝓝[>] 0) (𝓝 0) from nhdsWithin_le_nhds).const_add (min a b) |>.mul_const (contactSlope D).toReal)
  apply ge_of_tendsto ht
  filter_upwards [self_mem_nhdsWithin] with t ht'
  have ht' : 0 < t := ht'
  obtain ⟨p,hp,hp'⟩ := exists_rat_btwn (lt_add_of_pos_right a ht')
  obtain ⟨q,hq,hq'⟩ := exists_rat_btwn (lt_add_of_pos_right b ht')
  let u : PositiveLength := ⟨p,by exact_mod_cast ha.trans hp⟩
  let v : PositiveLength := ⟨q,by exact_mod_cast hb.trans hq⟩
  refine (hm a b _ _ ha hb hp.le hq.le).trans ((le_contactSlope D u v).trans ?_)
  rw [ENNReal.ofReal_mul (add_nonneg (le_min ha.le hb.le) ht'.le),
    ENNReal.ofReal_toReal hs,← min_add_add_right]
  exact mul_le_mul_of_nonneg_right (ENNReal.ofReal_le_ofReal (min_le_min hp'.le hq'.le)) bot_le

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {D : X → ℝ → ℝ → ℝ≥0∞} {d : ℕ → X → ℝ → ℝ → ℝ} {S : ℕ → X → ℝ}

theorem LowerContact.slope_measurable (h : LowerContact μ D d) :
    AEMeasurable (fun x => contactSlope (D x)) μ := by
  unfold contactSlope
  apply AEMeasurable.iSup
  intro p
  apply AEMeasurable.iSup
  intro q
  simp only [div_eq_mul_inv]
  exact (h.target _ _ (length_pos p) (length_pos q)).mul_const _

variable [IsFiniteMeasure μ]

theorem LowerContact.extract_slope (h : LowerContact μ D d)
    (hs : ∀ᵐ x ∂μ, ∀ j a b, 0 < a → 0 < b → d j x a b ≤ min a b * S j x) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ᵐ x ∂μ,
      contactSlope (D x) ≤ liminf (fun j => ENNReal.ofReal (S (φ j) x)) atTop := by
  obtain ⟨φ,hφ,hx⟩ := h.extract_table (ι := PositiveLength × PositiveLength)
    (a := fun p => length p.1) (b := fun p => length p.2)
    (fun p => length_pos p.1) (fun p => length_pos p.2)
  refine ⟨φ,hφ,?_⟩
  filter_upwards [hx,hs] with x hx hs
  apply iSup_le
  intro p
  apply iSup_le
  intro q
  have hp := length_pos p
  have hq := length_pos q
  rw [ENNReal.div_le_iff' (ENNReal.ofReal_pos.mpr (lt_min hp hq)).ne' ENNReal.ofReal_ne_top,
    ← ENNReal.liminf_const_mul_of_ne_top ENNReal.ofReal_ne_top]
  refine (hx (p,q)).trans (liminf_le_liminf (.of_forall fun j => ?_))
  rw [← ENNReal.ofReal_mul (lt_min hp hq).le]
  exact ENNReal.ofReal_le_ofReal (hs _ _ _ hp hq)

theorem LowerContact.fatou (h : LowerContact μ D d)
    (hm : ∀ j, AEMeasurable (S j) μ)
    (hs : ∀ᵐ x ∂μ, ∀ j a b, 0 < a → 0 < b → d j x a b ≤ min a b * S j x) :
    (∫⁻ x, contactSlope (D x) ∂μ) ≤
      liminf (fun j => ∫⁻ x, ENNReal.ofReal (S j x) ∂μ) atTop := by
  obtain ⟨ψ,hψ,hψ'⟩ := exists_seq_tendsto_liminf
    (u := fun j => ∫⁻ x, ENNReal.ofReal (S j x) ∂μ) (f := atTop)
  obtain ⟨φ,hφ,hx⟩ := (h.comp hψ').extract_slope (S := fun i => S (ψ i))
    (hs.mono fun _ hx i => hx (ψ i))
  refine (lintegral_mono_ae hx).trans ((lintegral_liminf_le' (u := atTop)
    (fun j => (hm (ψ (φ j))).ennreal_ofReal)).trans_eq ?_)
  exact (hψ.comp hφ.tendsto_atTop).liminf_eq

end UniqueCFT.Entropy.Sweep.Inner.Saturation
end
