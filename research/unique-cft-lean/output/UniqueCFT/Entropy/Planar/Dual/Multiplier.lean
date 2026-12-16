module

public import UniqueCFT.Entropy.Planar.Support
public import UniqueCFT.Entropy.Planar.Nested.Invariant

/-! Recognition of a compressed operator as multiplication on a record.
An indicator test bounds the value at the constant vector. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.Planar

open MeasureTheory Filter Set

variable {α : Type*} {m n v : MeasurableSpace α} [m₀ : MeasurableSpace α]
    {μ : Measure α} [Fact (m ≤ m₀)] [IsFiniteMeasure μ] {q : α → ℝ}

/-- An operator commuting with a record has bounded value on the unit
vector whenever that value is itself measurable on the record. -/
theorem vacuum_bound_of_commutes (hn : n ≤ m)
    {T : Op (Space m μ)} (ht : ∀ D ∈ readings m n μ, Commute D T)
    (hm : AEStronglyMeasurable[n] (T (vacuum m μ)).val μ) :
    ∀ᵐ ω ∂μ, ‖(T (vacuum m μ)).val ω‖ ≤ ‖T‖ + 1 := by
  let K := ‖T‖ + 1
  let s := {ω | K < ‖hm.mk _ ω‖}
  have hs : MeasurableSet[n] s :=
    (hm.stronglyMeasurable_mk.norm.measurable (measurableSet_Ioi (a := K)))
  let d := RecordBound.indicator_one (μ := μ) (hn _ hs)
  let x := d.op (vacuum m μ)
  have hD : d.op ∈ readings m n μ :=
    ⟨_, d, (RecordBound.indicator_one (μ := μ) hs).measurable, rfl⟩
  have hx : x.val =ᵐ[μ] s.indicator (fun _ => (1 : ℂ)) := indicator_vacuum (hn _ hs)
  have hy : T x = d.op (T (vacuum m μ)) :=
    DFunLike.congr_fun (ht _ hD).eq.symm (vacuum m μ)
  have hk : 0 ≤ K := add_nonneg (norm_nonneg _) zero_le_one
  have hl : K * ‖x‖ ≤ ‖T x‖ := by
    rw [hy, ← Real.norm_of_nonneg hk, ← norm_smul]
    change ‖K • x.val‖ ≤ ‖(d.op (T (vacuum m μ))).val‖
    apply Lp.norm_le_norm_of_ae_le
    filter_upwards [hm.ae_eq_mk, hx, d.op_ae (T (vacuum m μ)), Lp.coeFn_smul K x.val]
      with ω he hx' hd hs'
    rw [hs', hd, Pi.smul_apply, hx', he]
    by_cases hω : ω ∈ s
    · have hlt : K < ‖hm.mk _ ω‖ := hω
      simpa [Set.indicator, hω, norm_smul, abs_of_nonneg hk] using hlt.le
    · simp [Set.indicator, hω]
  have hz : x = 0 := by
    have hu := hl.trans (T.le_opNorm x)
    rw [show K = ‖T‖ + 1 from rfl, add_mul, one_mul] at hu
    exact norm_le_zero_iff.mp (le_of_add_le_add_left (hu.trans (add_zero _).symm.le))
  have hzero : x.val =ᵐ[μ] fun _ => (0 : ℂ) := hz ▸ Lp.coeFn_zero ℂ 2 μ
  filter_upwards [hm.ae_eq_mk, hx, hzero] with ω he hx' hz'
  rw [he]
  exact le_of_not_gt fun hω => by
    have hs' : ω ∈ s := hω
    simpa [hs'] using hx'.symm.trans hz'

variable {g : α → ℂ}

omit [IsFiniteMeasure μ] in
theorem mul_commutes_readings (hg : AEStronglyMeasurable[m] g μ)
    (hb : ∃ K : ℝ, ∀ᵐ ω ∂μ, ‖g ω‖ ≤ K) :
    ∀ D ∈ readings m v μ, Commute D (mul m μ g hg hb) := by
  rintro _ ⟨_, h, _, rfl⟩
  apply operator_ext
  intro x
  filter_upwards [h.op_ae (mul m μ g hg hb x), mul_ae m μ g hg hb x,
    mul_ae m μ g hg hb (h.op x), h.op_ae x] with ω h₁ h₂ h₃ h₄
  exact h₁.trans (Eq.trans (by rw [h₂, h₄, mul_left_comm]) h₃.symm)

omit [IsFiniteMeasure μ] in
theorem mul_mem_stage (h : Correction m n μ q) (hg : AEStronglyMeasurable[m] g μ)
    (hb : ∃ K : ℝ, ∀ᵐ ω ∂μ, ‖g ω‖ ≤ K)
    (hv : AEStronglyMeasurable[v] g μ) : mul m μ g hg hb ∈ h.stage v := by
  let a : RecordBound μ m (fun x => (g x).re) :=
    ⟨Complex.continuous_re.comp_aestronglyMeasurable hg, hb.choose,
      hb.choose_spec.mono fun _ hx => (Complex.abs_re_le_norm _).trans hx⟩
  let b : RecordBound μ m (fun x => (g x).im) :=
    ⟨Complex.continuous_im.comp_aestronglyMeasurable hg, hb.choose,
      hb.choose_spec.mono fun _ hx => (Complex.abs_im_le_norm _).trans hx⟩
  have he : mul m μ g hg hb = a.op + Complex.I • b.op := by
    apply operator_ext
    intro x
    filter_upwards [mul_ae m μ g hg hb x, a.op_ae x, b.op_ae x,
      Lp.coeFn_add (a.op x).val (Complex.I • (b.op x).val),
      Lp.coeFn_smul Complex.I (b.op x).val] with ω hh ha hb' hs ht
    refine hh.trans (Eq.trans ?_ hs.symm)
    rw [Pi.add_apply, ht, Pi.smul_apply, smul_eq_mul, ha, hb', ← mul_assoc,
      mul_comm Complex.I, ← add_mul, Complex.re_add_im]
  rw [he]
  exact add_mem (h.reading_mem ⟨_, a, Complex.continuous_re.comp_aestronglyMeasurable hv, rfl⟩)
    ((h.stage v).toStarSubalgebra.smul_mem
      (h.reading_mem ⟨_, b, Complex.continuous_im.comp_aestronglyMeasurable hv, rfl⟩) _)

end UniqueCFT.Entropy.Planar
end
