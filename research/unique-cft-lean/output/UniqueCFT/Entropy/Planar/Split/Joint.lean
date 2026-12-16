module

public import UniqueCFT.Entropy.Planar.Nested.Invariant

/-! Full support of the smaller projection in the common first
diagonal. Divide a vector fixed by both updates by the common positive
reference vector. The quotient is simultaneously readable on both
exteriors and hence on their intersection. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar.Correction

open MeasureTheory Filter

variable {α : Type*} {m n n' E Z v K : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [Fact (m ≤ m₀)] [IsFiniteMeasure μ] {q p r : α → ℝ}
    (a : Correction m n μ q) (b : Correction m n' μ p) (c : Correction m Z μ r)

theorem quotient_adapted (hc : a.op * c.op = c.op)
    {x : Space m μ} (hx : a.op x = x) : AEStronglyMeasurable[n] (c.inverse.op x).val μ := by
  let Ω := vacuum m μ
  have hΩ : AEStronglyMeasurable[Z] Ω.val μ :=
    aestronglyMeasurable_const.congr (vacuum_ae m μ).symm
  have hy : a.op (c.root.op Ω) = c.root.op Ω := by
    have he := congrArg (fun T : Op (Space m μ) => T (c.root.op Ω)) hc
    change a.op (c.op (c.root.op Ω)) = c.op (c.root.op Ω) at he
    rwa [c.fixes hΩ] at he
  apply (((a.fixed x).mp hx).mul ((a.fixed _).mp hy).inv₀).congr
  filter_upwards [c.root.op_ae Ω,vacuum_ae m μ,a.positive,c.positive,c.inverse.op_ae x]
    with ω hy' hΩ' hq hr he
  rw [← div_eq_mul_inv]
  change (((Real.sqrt (q ω))⁻¹ : ℝ) : ℂ) * x.val ω /
    ((((Real.sqrt (q ω))⁻¹ : ℝ) : ℂ) * (c.root.op Ω).val ω) = _
  rw [he,hy',show Ω.val ω = 1 from hΩ', mul_one,
    mul_div_mul_left _ _ (Complex.ofReal_ne_zero.mpr
      (inv_ne_zero (Real.sqrt_pos.mpr hq).ne')),Complex.ofReal_inv,div_eq_mul_inv,mul_comm]

/-- Testing only the intervening ring and the smaller projection
detects all operators on the two-update corner. -/
theorem joint_annihilator (hab : Commute a.op b.op)
    (ha : a.op * c.op = c.op) (hb : b.op * c.op = c.op)
    (hk : K ≤ m) (hz : Z ≤ K) (he : E ≤ K) (hv : E ≤ v)
    (hjoin : JointEvents μ K Z E)
    (hint : ∀ {f : α → ℂ}, Integrable f μ → AEStronglyMeasurable[n] f μ →
      AEStronglyMeasurable[n'] f μ → AEStronglyMeasurable[K] f μ)
    (T : Op (Space m μ)) (ht : ∀ D ∈ readings m v μ, T * D * c.op = 0) :
    T * a.op * b.op = 0 := by
  apply ContinuousLinearMap.ext
  intro w
  let x := a.op (b.op w)
  have hx : a.op x = x := DFunLike.congr_fun a.starProjection.isIdempotentElem.eq _
  have hy : b.op x = x := by
    change (b.op * (a.op * b.op)) w = (a.op * b.op) w
    rw [← mul_assoc,hab.symm.eq, mul_assoc,b.starProjection.isIdempotentElem.eq]
  have hs := hint ((Lp.memLp (c.inverse.op x).val).integrable (by norm_num))
    (a.quotient_adapted c ha hx) (b.quotient_adapted c hb hy)
  have heq : (T * c.root.op) (c.inverse.op x) = 0 := by
    apply hjoin.operator_zero_readings hk hz he _ hs
    intro y hy' D hD
    have hD' := ht D (readings_mono hv hD)
    have hd : Commute c.root.op D := by
      obtain ⟨_,hf,_,rfl⟩ := hD
      exact c.root.op_commute hf
    change T ((c.root.op * D) y) = 0
    rw [hd.eq]
    change T (D (c.root.op y)) = 0
    calc
      _ = (T * D * c.op) (c.root.op y) := congrArg (fun z => T (D z)) (c.fixes hy').symm
      _ = _ := by rw [hD']; rfl
  change T (c.root.op (c.inverse.op x)) = 0 at heq
  rw [c.root_inverse_apply] at heq
  exact heq

end UniqueCFT.Entropy.Planar.Correction
end
