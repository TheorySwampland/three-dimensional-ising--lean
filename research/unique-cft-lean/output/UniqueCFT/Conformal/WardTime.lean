module

public import UniqueCFT.Conformal.InfinitesimalTime
public import UniqueCFT.Conformal.WardRotation

/-! Extension of the scalar time Ward identity from the time-separated
region to all distinct configurations, followed by rotation of the direction. -/

@[expose] public section
noncomputable section
namespace UniqueCFT

open QFTInfra.Foundation QFTModel.Ising3D.QuantumFieldTheory Filter
open scoped Topology ContDiff

/-- A small displacement with velocity given by the insertion label
separates all time components, including arbitrary initial ties. -/
theorem exists_time_separating_curve {n : ℕ} (x : Config 2 n) :
    ∃ y : ℝ → Config 2 n, Tendsto y (𝓝[>] 0) (𝓝 x) ∧
      ∀ᶠ t in 𝓝[>] (0 : ℝ), Function.Injective (fun i => y t i 0) := by
  let v : Config 2 n := fun i _ => (i.val : ℝ)
  let y := fun t : ℝ => x + t • v
  have hy : Continuous y := by unfold y; fun_prop
  have hy0 : y 0 = x := by simp [y]
  refine ⟨y, hy0 ▸ (hy.tendsto 0).mono_left nhdsWithin_le_nhds, ?_⟩
  change ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ i j : Fin n, y t i 0 = y t j 0 → i = j
  refine eventually_all.mpr fun i => eventually_all.mpr fun j => ?_
  by_cases h : x i 0 = x j 0
  · have hpos : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t := self_mem_nhdsWithin
    filter_upwards [hpos] with t ht
    intro he
    simp only [y, v, Pi.add_apply, Pi.smul_apply, smul_eq_mul, h, add_right_inj] at he
    exact Fin.ext (Nat.cast_injective (mul_left_cancel₀ ht.ne' he))
  · have hc : Continuous (fun t => y t i 0 - y t j 0) := by fun_prop
    have hne : y 0 i 0 - y 0 j 0 ≠ 0 := by rw [hy0]; exact sub_ne_zero.mpr h
    filter_upwards [(hc.continuousAt.eventually_ne hne).filter_mono nhdsWithin_le_nhds]
      with t ht
    exact fun e => (ht (sub_eq_zero.mpr e)).elim

variable {Δ : ℝ} {K : CorrelationKernel}

/-- The time Ward identity extends across equal times by continuity of the
first derivative, provided the spacetime points themselves are distinct. -/
theorem TimeWardIdentity.time_axis (h : TimeWardIdentity Δ K)
    (hs : ∀ n, ContDiffOn ℝ ∞ (K n) {x | Function.Injective x}) :
    WardInDirection Δ K (Pi.single 0 1) := by
  intro n x hx
  let V := fun y : Config 2 n => fun i => wardVector (Pi.single 0 1) (y i)
  let F := fun y : Config 2 n =>
    fderiv ℝ (K n) y (V y) + (2 * Δ * ∑ i, y i 0) * K n y
  have hV : Continuous V := by unfold V wardVector sqLength dotProduct; fun_prop
  have hS : Continuous (fun y : Config 2 n => 2 * Δ * ∑ i, y i 0) := by fun_prop
  have hk := (hs n).contDiffAt ((isOpen_distinct_config n).mem_nhds hx)
  have hF : ContinuousAt F x :=
    ((hk.continuousAt_fderiv (by simp)).clm_apply hV.continuousAt).add
      (hS.continuousAt.mul hk.continuousAt)
  obtain ⟨y, hy, he⟩ := exists_time_separating_curve x
  have heq : (F ∘ y) =ᶠ[𝓝[>] (0 : ℝ)] fun _ => 0 :=
    he.mono fun t ht => h n (y t) ht
  have h0 := tendsto_nhds_unique (hF.tendsto.comp hy) (tendsto_const_nhds.congr' heq.symm)
  simp only [single_dotProduct, one_mul]
  exact h0

/-- Time-separated configurations and one coordinate direction suffice
for the full Ward identity of a smooth similarity-covariant kernel. -/
theorem TimeWardIdentity.ward_identity (h : TimeWardIdentity Δ K)
    (hs : ∀ n, ContDiffOn ℝ ∞ (K n) {x | Function.Injective x})
    (hsim : SimilarityCovariant Δ K) : WardIdentity Δ K :=
  ward_identity_of_time_axis (h.time_axis hs) hs hsim

end UniqueCFT
end
