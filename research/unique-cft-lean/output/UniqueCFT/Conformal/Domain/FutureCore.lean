module

public import UniqueCFT.Conformal.Domain.Mollify
public import UniqueCFT.Conformal.Domain.Conjugate
import Mathlib.Analysis.Calculus.BumpFunction.Normed
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct

/-! Time smoothing inside the commutant of a future algebra. A kernel
supported at negative times keeps every translate in that commutant.
Cyclicity of the commutant therefore supplies an energy core without a
second, enlarged cone. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Magnetic

open MeasureTheory Filter Set Diamond.Domain
open scoped Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℂ E] [CompleteSpace E]
    {U : OneParameterUnitaryGroup E} {M : VonNeumannAlgebra E} {Ω : E}

/-- Half-sided stability in the direction of the past. -/
def PastStable (U : OneParameterUnitaryGroup E) (M : VonNeumannAlgebra E) : Prop :=
  ∀ (t : ℝ), t ≤ 0 → ∀ X ∈ M.commutant,
    (U.U t).comp (X.comp (U.U (-t))) ∈ M.commutant

private theorem window_commutant (hp : PastStable U M) (hv : ∀ t, U.U t Ω = Ω)
    {f : ℝ → ℝ} (hf : Continuous f) (hc : HasCompactSupport f)
    (hs : ∀ s ∈ tsupport f, s ≤ 0) {r : ℝ} (hr : 0 < r)
    {X : E →L[ℂ] E} (hx : X ∈ M.commutant) :
    ∃ Y ∈ M.commutant, Y Ω = window U f r (X Ω) := by
  let Z := translated U r X 1 1
  refine ⟨Z.average hf hc, Z.average_mem_commutant hf hc ?_, ?_⟩
  · intro s h
    exact hp (r*s) (mul_nonpos_of_nonneg_of_nonpos hr.le (hs s h)) X hx
  · exact Z.average_on_window (T := 1) (x := X Ω) (h := r) (U := U) hf hc
      fun s _ => by simp only [Z, translated, ContinuousLinearMap.comp_apply,
        one_apply_eq_self,hv]

/-- Graph approximation by vacuum vectors of bounded operators in the
commutant. The input vector need not be localized. -/
theorem past_core (hc : Modular.Cyclic M.commutant Ω) (hp : PastStable U M)
    (hv : ∀ t, U.U t Ω = Ω) {x : E} (hx : x ∈ U.generatorDomain) :
    ∃ y : ℕ → E,
      (∀ n, y n ∈ U.generatorDomain ∧ ∃ X ∈ M.commutant, X Ω = y n) ∧
      Tendsto y atTop (𝓝 x) ∧ Tendsto (fun n => energy U (y n)) atTop (𝓝 (energy U x)) := by
  let b : ContDiffBump (-2 : ℝ) := ⟨1/2,1,by norm_num,by norm_num⟩
  let f := b.normed volume
  have hf : ContDiff ℝ 1 f := b.contDiff_normed
  have hk : HasCompactSupport f := b.hasCompactSupport_normed
  have hi : ∫ s : ℝ, f s = 1 := b.integral_normed
  have hs (s : ℝ) (h : s ∈ tsupport f) : s ≤ 0 := by
    rw [show tsupport f = Metric.closedBall (-2) 1 from b.tsupport_normed_eq,
      Metric.mem_closedBall,Real.dist_eq,abs_le] at h
    linarith
  let D : Set E := {z | z ∈ U.generatorDomain ∧ ∃ X ∈ M.commutant, X Ω = z}
  let G (z : E) := (z,energy U z)
  have he (r : ℝ) (hr : 0 < r) : G (window U f r x) ∈ closure (G '' D) := by
    have hg : Continuous (fun y => G (window U f r y)) :=
      (continuous_window U hf.continuous hk r).prodMk
        (continuous_window_energy U hf hk hr.ne')
    apply closure_minimal _ (isClosed_closure.preimage hg) (hc x)
    rintro _ ⟨X, rfl⟩
    exact subset_closure ⟨_,⟨window_mem U hf hk hr.ne' _,
      window_commutant hp hv hf.continuous hk hs hr X.property⟩,rfl⟩
  have hx' : G x ∈ closure (G '' D) :=
    isClosed_closure.mem_of_tendsto
      ((window_tendsto U hf.continuous hk hi x).prodMk_nhds
        (energy_window_tendsto U hf.continuous hk hi hx))
      (Filter.Eventually.mono self_mem_nhdsWithin fun r hr => he r hr)
  obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp hx'
  choose y hy hgraph using hw
  rw [← show (fun n => G (y n)) = w from funext hgraph] at ht
  exact ⟨y,hy,ht.fst_nhds,ht.snd_nhds⟩

end UniqueCFT.Magnetic
end
