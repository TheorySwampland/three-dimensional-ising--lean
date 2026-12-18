module

public import StressTensor.KernelGerm.Recovery
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure

/-! Weak cluster points on the magnetic subspace can be tested against
uniformly bounded moving observations. A weak limit on the entire
auxiliary coupling is unnecessary. -/

@[expose] public section
noncomputable section
namespace StressTensor.KernelGerm

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open UniqueCFT UniqueCFT.Transfer UniqueCFT.Mixing UniqueCFT.Entropy.Kosaki
open UniqueCFT.Coupling (localField localField_le law limit_law)
open StressTensor.KernelScale (space)
open scoped Topology RealInnerProductSpace

variable {ν : CriticalState} {p : NormalizationTest} {a : ℕ → ℝ} {μ : FieldLaw}
    {A : ℕ → Finset Site} {U : Set (Point 2)} {r : Realization ν p a μ}
    {k : ℕ → ℕ} {x y b : Lp ℝ 2 μ.toMeasure}

def ProjectsTo (r : Realization ν p a μ) (A : ℕ → Finset Site)
    (k : ℕ → ℕ) (x y : Lp ℝ 2 μ.toMeasure) : Prop :=
  ∀ b, Tendsto (fun n => ⟪bulkMap μ b,
    (spinSpace (r.measure (k n)) (A (k n))).starProjection (bulkMap μ x)⟫)
    atTop (𝓝 ⟪b,y⟫)

theorem ProjectsTo.comp (h : ProjectsTo r A k x y) {l : ℕ → ℕ}
    (hl : Tendsto l atTop atTop) : ProjectsTo r A (k ∘ l) x y :=
  fun b => (h b).comp hl

theorem ProjectsTo.orthogonal (h : ProjectsTo r A k x y)
    (hk : Tendsto k atTop atTop) (hc : Covers a A U)
    (hz : (space μ U).starProjection x = 0) :
    (space μ U).starProjection y = 0 := by
  let P := space μ U
  let b := P.starProjection y
  have hb : b ∈ P := P.starProjection_apply_mem y
  have hl := ((recovery r hc b hb).comp hk).inner (𝕜 := ℝ) (tendsto_const_nhds (x := bulkMap μ x))
  rw [LinearIsometry.inner_map_map] at hl
  have he : ⟪b,y⟫ = ⟪b,x⟫ := by
    refine tendsto_nhds_unique (h b) (hl.congr fun n => ?_)
    exact Submodule.inner_starProjection_left_eq_right _ _ _
  have hx := Submodule.starProjection_inner_eq_zero x b hb
  have hy := Submodule.starProjection_inner_eq_zero y b hb
  change P.starProjection x = 0 at hz
  rw [hz, sub_zero] at hx
  rw [inner_sub_left, real_inner_comm b y, he, real_inner_comm x b, hx, zero_sub,
    neg_eq_zero] at hy
  exact inner_self_eq_zero.mp hy

/-- The ordinary lattice representative of each bounded prediction.
The same F works against all tests and all further subsequences. -/
def Represents (r : Realization ν p a μ) (A : ℕ → Finset Site)
    (x : Lp ℝ 2 μ.toMeasure) (F : ℕ → SpinConfiguration → ℝ) : Prop :=
  (∀ n, SpinLocal (A n) (F n)) ∧ (∀ n τ, |F n τ| ≤ 1) ∧
    ∀ n, (spinSpace (r.measure n) (A n)).starProjection (bulkMap μ x) =ᵐ[law μ]
      fun ω => F n (r.spin n ω)

theorem exists_prediction (r : Realization ν p a μ) (A : ℕ → Finset Site)
    (hx : ∀ᵐ ξ ∂μ.toMeasure, |x ξ| ≤ 1) :
    ∃ F, Represents r A x F := by
  have hb : ∀ᵐ ω ∂law μ, |bulkMap μ x ω| ≤ 1 := by
    filter_upwards [Lp.coeFn_compMeasurePreserving x (limit_law μ),
      (limit_law μ).quasiMeasurePreserving.ae hx] with ω he hω
    exact (congrArg abs he).trans_le hω
  choose F lf hf he using fun n => spin_projection_bounded (r.measure n) (A n) zero_le_one hb
  exact ⟨F, lf, hf, he⟩

theorem ProjectsTo.reading (h : ProjectsTo r A k x y)
    {F : ℕ → SpinConfiguration → ℝ} (hF : Represents r A x F)
    {H : ℕ → Coupling.Space → ℝ} (hm : ∀ n, Measurable (H n))
    {C : ℝ} (hb : ∀ n ω, |H n ω| ≤ C)
    (ht : ∀ᵐ ω ∂law μ, Tendsto (fun n => H n ω) atTop (𝓝 (bulkMap μ b ω))) :
    Tendsto (fun n => ∫ ω, F (k n) (r.spin (k n) ω) * H n ω ∂law μ)
      atTop (𝓝 ⟪b, y⟫) := by
  have hi (n : ℕ) : MemLp (H n) 2 (law μ) :=
    MemLp.of_bound (hm n).aestronglyMeasurable C (ae_of_all _ fun ω =>
      (Real.norm_eq_abs _).trans_le (hb n ω))
  let u n := (hi n).toLp _
  have he (n) : u n =ᵐ[law μ] H n := (hi n).coeFn_toLp
  have hu : Tendsto u atTop (𝓝 (bulkMap μ b)) := by
    refine tendsto_L2_of_bound (K := C) ?_ ?_
    · exact fun n => (he n).mono fun ω hω => (congrArg abs hω).trans_le (hb n ω)
    filter_upwards [ht, ae_all_iff.mpr he] with ω hw he'
    exact hw.congr fun n => (he' n).symm
  refine (moving_projection_pair (Q := fun n => spinSpace (r.measure (k n)) (A (k n)))
    (x := x) hu (h b)).congr fun n => ?_
  rw [L2.inner_def]
  refine integral_congr_ae ?_
  filter_upwards [he n, hF.2.2 (k n)] with ω h₁ h₂
  rw [Real.inner_apply, h₁, h₂, mul_comm]

/-- On any prescribed subsequence of the mesh one may pass to a
further subsequence on which the desired representatives converge a.e. -/
theorem ae_sample {G : ℕ → SpinConfiguration → ℝ} {u : ℕ → Lp ℝ 2 (law μ)}
    (hu : Tendsto u atTop (𝓝 (bulkMap μ b)))
    (he : ∀ n, u n =ᵐ[law μ] fun ω => G n (r.spin n ω))
    (hk : Tendsto k atTop atTop) :
    ∃ i : ℕ → ℕ, StrictMono i ∧ ∀ᵐ ω ∂law μ,
      Tendsto (fun n => G (k (i n)) (r.spin (k (i n)) ω)) atTop (𝓝 (bulkMap μ b ω)) := by
  obtain ⟨i, hi, ht⟩ := (tendstoInMeasure_of_tendsto_Lp (hu.comp hk)).exists_seq_tendsto_ae
  refine ⟨i, hi, ?_⟩
  filter_upwards [ht, ae_all_iff.mpr he] with ω hw he'
  exact hw.congr fun n => he' _

end StressTensor.KernelGerm
end
