module

public import UniqueCFT.Conformal.Spectrum.Transfer

/-! An insertion strictly between the two halves of an ordered word.
The reflected outer product belongs to L², even when either word is
empty. Consequently weak matrix elements of a single inserted field
are continuous in the L² topology of the field law. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.GNS.Spectrum.Wick

open MeasureTheory Filter Set
open QFTInfra.Foundation QFTInfra.WightmanAxiom QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory
open scoped InnerProductSpace ComplexConjugate Topology

variable {n m : ℕ} {b : ℝ} {g : RealTest} {ν : CriticalState} {p : NormalizationTest}
    {a : ℕ → ℝ} {μ : FieldLaw} {E : Euclidean 2} {R : WightmanFamily 2}

def insertWord (hb : 0 < b) (hg : HasCompactSupport (g : Point 2 → ℝ))
    (hs : ∀ x ∈ tsupport (g : Point 2 → ℝ), x 0 ∈ Ioo 0 b)
    (v : OrderedTest m) : OrderedTest (m+1) where
  f := Fin.cons g (shiftWord hb.le v).f
  compact i := by
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using hg
    | succ i => simpa only [Fin.cons_succ] using (shiftWord hb.le v).compact i
  positive i := by
    cases i using Fin.cases with
    | zero => simpa only [Fin.cons_zero] using fun x hx => (hs x hx).1
    | succ i => simpa only [Fin.cons_succ] using (shiftWord hb.le v).positive i
  ordered i j hij := by
    cases j using Fin.cases with
    | zero => exact False.elim (Fin.not_lt_zero _ hij)
    | succ j =>
      cases i using Fin.cases with
      | zero =>
        simp only [Fin.cons_zero, Fin.cons_succ]
        intro x hx y hy
        have hy' := v.positive j _ ((shift_support _ _ _).mp hy)
        rw [Pi.sub_apply, timeVec_zero] at hy'
        exact (hs x hx).2.trans (sub_pos.mp hy')
      | succ i =>
        simpa only [Fin.cons_succ] using
          (shiftWord hb.le v).ordered i j (Fin.succ_lt_succ_iff.mp hij)

theorem insertWord_eval (hb : 0 < b) (hg : HasCompactSupport (g : Point 2 → ℝ))
    (hs : ∀ x ∈ tsupport (g : Point 2 → ℝ), x 0 ∈ Ioo 0 b)
    (v : OrderedTest m) (ω : TemperedField) :
    (insertWord hb hg hs v).eval ω = (ω g : ℂ) * (shiftWord hb.le v).eval ω := by
  simp only [OrderedTest.eval, insertWord, Fin.prod_univ_succ, Fin.cons_zero,
    Fin.cons_succ, Complex.ofReal_mul]

variable (hμ : IsSubsequentialScalingLimit ν p a μ)

/-- Pair a scalar reading against both exterior Euclidean words. -/
def reflectedReading (u : OrderedTest n) (v : OrderedTest m) (q : Lp ℝ 2 μ.toMeasure) : ℂ :=
  ↑⟪(field_product_memLp hμ (reflectedTests u v)).toLp _, q⟫_ℝ

theorem continuous_reflectedReading (u : OrderedTest n) (v : OrderedTest m) :
    Continuous (reflectedReading hμ u v) := by
  unfold reflectedReading
  fun_prop

theorem reflectedReading_eq {θ : TemperedField → TemperedField}
    (hθ : ∀ ω f, θ ω f = ω (reflectTest f))
    (u : OrderedTest n) (v : OrderedTest m) {q : Lp ℝ 2 μ.toMeasure}
    {Q : TemperedField → ℝ} (hq : q =ᵐ[μ.toMeasure] Q) :
    reflectedReading hμ u v q =
      ∫ ω, conj (u.eval (θ ω)) * ((Q ω : ℂ) * v.eval ω) ∂μ.toMeasure := by
  rw [reflectedReading, MeasureTheory.L2.inner_def, ← integral_complex_ofReal]
  apply integral_congr_ae
  filter_upwards [hq, (field_product_memLp hμ (reflectedTests u v)).coeFn_toLp] with ω hq' hw
  rw [hq', hw]
  simp only [Real.inner_apply, reflectedTests, OrderedTest.eval, hθ,
    Complex.conj_ofReal, Fin.prod_univ_add, Fin.append_left, Fin.append_right,
    Complex.ofReal_mul]
  ring

theorem Pair.inner_insertWord (h : Pair E R) (hE : IsSchwingerFamilyOf μ E)
    {θ : TemperedField → TemperedField} (hθ : ∀ ω f, θ ω f = ω (reflectTest f))
    (u : OrderedTest n) (v : OrderedTest m)
    (hb : 0 < b) (hg : HasCompactSupport (g : Point 2 → ℝ))
    (hs : ∀ x ∈ tsupport (g : Point 2 → ℝ), x 0 ∈ Ioo 0 b)
    {q : Lp ℝ 2 μ.toMeasure} (hq : q =ᵐ[μ.toMeasure] fun ω => ω g) :
    ⟪h.word u,h.word (insertWord hb hg hs v)⟫_ℂ =
      reflectedReading hμ u (shiftWord hb.le v) q := by
  rw [reflectedReading_eq hμ hθ _ _ hq, h.inner_word_integral hE hθ]
  exact integral_congr_ae (.of_forall fun ω => by simp only [insertWord_eval])

end UniqueCFT.GNS.Spectrum.Wick
end
