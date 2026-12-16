module

public import UniqueCFT.Entropy.WordArm
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Recovering the complete conditional information from separated
interior probes. Only the mutual informations of the probes themselves
must be finite. The full arms are allowed to touch the disk. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra

open MeasureTheory Filter Set Kosaki
open scoped ENNReal Topology
variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H] [CompleteSpace H]
    {Ω : H} {A B P Q X Y : VonNeumannAlgebra H}
    {U V : ℕ → VonNeumannAlgebra H} {K : ℝ≥0∞}

/-- Finiteness of the actual integral representing mutual information. -/
def FiniteInfo (Ω : H) (A B : VonNeumannAlgebra H) : Prop :=
  IntegrableOn (integrand (resolvent Ω A B)) (Ioi 0)

theorem FiniteInfo.mono (hf : FiniteInfo Ω A B) (hΩ : ‖Ω‖ = 1) (hp : P ≤ A) (hq : Q ≤ B) :
    FiniteInfo Ω P Q := by
  apply Integrable.mono_nonneg hf
    ((integrand_continuous hΩ P Q).aestronglyMeasurable measurableSet_Ioi)
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact integrand_nonneg hΩ P Q ht
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact sub_le_sub (resolvent_mono hΩ hp hq ht) le_rfl

theorem FiniteInfo.swap (hf : FiniteInfo Ω A B) (hΩ : ‖Ω‖ = 1) (hab : Apart A B) :
    FiniteInfo Ω B A := by
  apply Integrable.congr hf
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  exact congrArg (fun x => x - 1/(1+t)) (resolvent_swap hΩ hab ht)

/-- Strong recovery at the right side of a separated mutual information. -/
theorem FiniteInfo.tendsto_inner (hf : FiniteInfo Ω A B) (hΩ : ‖Ω‖ = 1)
    (hi : Inner Ω U B) :
    Tendsto (fun n => mutualInfo Ω A (U n)) atTop (𝓝 (mutualInfo Ω A B)) := by
  apply tendsto_integral_of_dominated_convergence
    (F := fun n => integrand (resolvent Ω A (U n))) (f := integrand (resolvent Ω A B))
    (integrand (resolvent Ω A B)) _ hf
  · intro n
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (integrand_nonneg hΩ _ _ ht)]
    exact sub_le_sub (resolvent_mono hΩ le_rfl (hi.subset n) ht) le_rfl
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact (hi.resolvent_tendsto hΩ A ht).sub_const _
  · exact fun n => (integrand_continuous hΩ A (U n)).aestronglyMeasurable measurableSet_Ioi

theorem FiniteInfo.tendsto_inner_left (hf : FiniteInfo Ω A B) (hΩ : ‖Ω‖ = 1)
    (hab : Apart A B) (hi : Inner Ω U A) :
    Tendsto (fun n => mutualInfo Ω (U n) B) atTop (𝓝 (mutualInfo Ω A B)) := by
  rw [mutual_swap hΩ hab]
  exact ((hf.swap hΩ hab).tendsto_inner hΩ hi).congr
    (fun n => mutual_swap hΩ (hab.symm.mono le_rfl (hi.subset n)))

/-- A separated probe may be tested directly by subtracting two finite
readings of the probe, even if the probe is not a matrix factor. -/
theorem FiniteInfo.charge_eq (hf : FiniteInfo Ω X (join P Y)) (hΩ : ‖Ω‖ = 1)
    (hc : Approximable P) (hx : Approximable X) (hy : Approximable Y)
    (hpy : Apart P Y) (hq : Apart (join P Y) X) :
    chargeAt Ω P (join P Y) X = change Ω X P (join P Y) := by
  obtain ⟨U,hu⟩ := hx
  have hpx := hq.mono (le_join_left _ _) le_rfl
  have h1 := hf.tendsto_inner_left hΩ hq.symm (hu.inner Ω)
  have h2 := (hf.mono hΩ le_rfl (le_join_left _ _)).tendsto_inner_left hΩ hpx.symm (hu.inner Ω)
  exact tendsto_nhds_unique (hc.arm_tendsto hΩ hy hu hpy hpx
    (hq.mono (le_join_right _ _) le_rfl)) (ENNReal.tendsto_ofReal (h1.sub h2))

/-- Each pair of finite tests can be enlarged to a pair of separated
probes. A single upper bound on these differences controls the full
conditional mutual information. -/
theorem chargeAt_le_of_probes (hΩ : ‖Ω‖ = 1) (hc : Approximable P)
    (hu : Matrices atTop U X) (hv : Matrices atTop V Y)
    (hpy : Apart P Y) (ha : Apart (join P Y) X)
    (hprobe : ∀ i j, ∃ A : VonNeumannAlgebra H,
      U i ≤ A ∧ chargeAt Ω P (join P (V j)) A ≤ K) :
    chargeAt Ω P (join P Y) X ≤ K := by
  apply le_of_tendsto (hc.arm_tendsto hΩ ⟨V,hv⟩ hu hpy (ha.mono (le_join_left _ _) le_rfl)
    (ha.mono (le_join_right _ _) le_rfl))
  apply Eventually.of_forall
  intro i
  have hi := (hv.adjoin P Ω).mutual_tendsto hΩ (hu.factor i) (ha.symm.mono (hu.subset i) le_rfl)
  apply le_of_tendsto (ENNReal.tendsto_ofReal (hi.sub_const (mutualInfo Ω (U i) P)))
  apply Eventually.of_forall
  intro j
  obtain ⟨A,hA,he⟩ := hprobe i j
  exact (change_le (hu.factor i) hA Ω P (join P (V j))).trans he

/-- For the upper comparison only the smaller reading needs a finite
integral. The larger reading is tested one matrix at a time. -/
theorem FiniteInfo.charge_le_of_matrix (hf : FiniteInfo Ω X P)
    (hΩ : ‖Ω‖ = 1) (hc : Approximable P) (hx : Approximable X) (hy : Approximable Y)
    (hpy : Apart P Y) (ha : Apart (join P Y) X)
    (h : ∀ A, Factor A → A ≤ X →
      ENNReal.ofReal (mutualInfo Ω A (join P Y) - mutualInfo Ω X P) ≤ K) :
    chargeAt Ω P (join P Y) X ≤ K := by
  by_cases hk : K = ⊤
  · rw [hk]
    exact le_top
  obtain ⟨U,hu⟩ := hx
  have hpx := ha.mono (le_join_left _ _) le_rfl
  have ht := hc.arm_tendsto hΩ hy hu hpy hpx (ha.mono (le_join_right _ _) le_rfl)
  have h1 := hf.tendsto_inner_left hΩ hpx.symm (hu.inner Ω)
  have h2 := ENNReal.tendsto_ofReal (h1.const_sub (K.toReal + mutualInfo Ω X P))
  rw [add_sub_cancel_right,ENNReal.ofReal_toReal hk] at h2
  apply le_of_tendsto_of_tendsto ht h2
  apply Eventually.of_forall
  intro n
  have hn := h (U n) (hu.factor n) (hu.subset n)
  rw [ENNReal.ofReal_le_iff_le_toReal hk, sub_le_iff_le_add] at hn
  exact ENNReal.ofReal_mono (sub_le_sub hn le_rfl)

end UniqueCFT.Entropy.PulseWord.Algebra
end
