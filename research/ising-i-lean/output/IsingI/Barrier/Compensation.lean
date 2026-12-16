module

public import IsingI.Barrier.Compact
public import IsingI.Barrier.Factor
public import IsingI.Barrier.GKS
public import IsingI.Barrier.MinMax
import Mathlib.Tactic.Linarith

/-!
# A nonnegative compensating field for separated sources

At the maximizing subcoupling, a positive penalty and the DSS covariance
comparison force strict sign agreement across every positive bond. Splitting
the positive-magnetization set at the cut then bounds the pressure. Removing
the penalty yields the inequality at the original coupling.
-/

@[expose] public section
noncomputable section
namespace IsingI.Barrier

open ConstructiveQFT.Model.Ising3D.ScalingLimit.DSS
open Set Filter
open scoped Topology

variable {V : Type*} [Fintype V] {J : V → V → ℝ} {F : Set V} {u v : V → ℝ}

/-- The constrained problem has a unique minimizer even without any
separation hypothesis on the field. -/
theorem existsUnique_minimizer (hJ : ∀ i j, 0 ≤ J i j) (hu : 0 ≤ u) (F : Set V) :
    ∃! b : V → ℝ, b ∈ cone F ∧ IsMinOn (fun x => P J (u - x)) (cone F) b := by
  obtain ⟨B, hBc, hB, hopt⟩ := exists_compact_box J hu F
  have hcont : Continuous (fun x => P J (u - x)) :=
    (continuous_P J).comp (continuous_const.sub continuous_id)
  obtain ⟨b, hb, hbm⟩ := hBc.exists_isMinOn hB hcont.continuousOn
  have ho := hopt J ⟨hJ, le_rfl⟩ b hb hbm
  refine ⟨b, ⟨ho.feasible, ho.isMinOn⟩, ?_⟩
  rintro c ⟨hc, hcm⟩
  by_contra hne
  exact (ho.strict hc (Ne.symm hne)).not_ge (hcm ho.feasible)

/-- The minimizer exists, is unique on the nonnegative cone, and reduces
the pressure of the combined field to at most the sum of separate pressures. -/
theorem exists_optimum (hJ : ∀ i j, 0 ≤ J i j) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : Separates J F u v) :
    ∃ c : V → ℝ, Optimum J (u + v) F c ∧ P J (u + v - c) ≤ P J u + P J v := by
  let H := u + v
  obtain ⟨B, hBc, hB, hopt⟩ := exists_compact_box J (add_nonneg hu hv) F
  have hun (K : V → V → ℝ) (hK : K ∈ Icc 0 J) (b : V → ℝ) (hb : b ∈ B)
      (c : V → ℝ) (hc : c ∈ B) (hbm : IsMinOn (fun x => P K (H - x)) B b)
      (hcm : IsMinOn (fun x => P K (H - x)) B c) : b = c := by
    by_contra hne
    exact ((hopt K hK b hb hbm).strict (hopt K hK c hc hcm).feasible hne).not_ge
      (hcm hb)
  have hcont : Continuous (fun x => P J (H - x)) :=
    (continuous_P J).comp (continuous_const.sub continuous_id)
  obtain ⟨c, hc, hcm⟩ := hBc.exists_isMinOn hB hcont.continuousOn
  refine ⟨c, hopt J ⟨hJ, le_rfl⟩ c hc hcm, ?_⟩
  have hlim : Tendsto (fun ε : ℝ => P J (H - c) - ε * (∑ i, ∑ j, J i j))
      (𝓝[>] 0) (𝓝 (P J (H - c))) := by
    have h0 : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) :=
      tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
    simpa only [zero_mul, sub_zero] using
      (tendsto_const_nhds (x := P J (H - c))).sub (h0.mul_const (∑ i, ∑ j, J i j))
  apply le_of_tendsto hlim
  filter_upwards [self_mem_nhdsWithin] with ε hε
  have he : 0 < ε := hε
  obtain ⟨K, hK, b, hb, hbm, hmax, hd⟩ :=
    exists_pressure_saddle (J := J) hJ hBc hB H ε hun
  have hbond (i j : V) (hij : 0 < K i j) :
      0 < mean K (H - b) i * mean K (H - b) j := by
    have hpos := he.trans_le (hd i j hij)
    have hcov := covariance_le_zero_field K hK.1 (H - b) i j
    linarith only [hpos, hcov]
  have hp : 0 ≤ ε * (∑ i, ∑ j, K i j) :=
    mul_nonneg he.le (Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => hK.1 i j)
  calc
    _ ≤ P K (H - b) - ε * (∑ i, ∑ j, K i j) := hmax c hc hcm
    _ ≤ P K (H - b) := sub_le_self _ hp
    _ ≤ P K u + P K v := (hopt K hK b hb hbm).split hK hu hv hs hbond
    _ ≤ _ := add_le_add (P_mono_coupling hK.1 hK.2 hu) (P_mono_coupling hK.1 hK.2 hv)

/-- Separator compensation with the pointwise active-site estimate and
the supporting-plane estimate for the cost. -/
theorem compensation (hJ : ∀ i j, 0 ≤ J i j) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : Separates J F u v) :
    ∃ b : V → ℝ, 0 ≤ b ∧ (∀ i, i ∉ F → b i = 0) ∧
      P J (u + v - b) ≤ P J u + P J v ∧
      (∀ i, 0 < b i → mean J b i ≤ 2 * mean J (u + v) i) ∧
      P J (u + v) - P J (u + v - b) ≤ ∑ i, b i * mean J (u + v) i := by
  obtain ⟨b, ho, hP⟩ := exists_optimum hJ hu hv hs
  exact ⟨b, ho.feasible.1, ho.feasible.2, hP, ho.active_bound hJ (add_nonneg hu hv),
    pressure_cost _ _ _⟩

/-- Inequality (8), with an attained minimum and the cost of its minimizer. -/
theorem cross_pressure (hJ : ∀ i j, 0 ≤ J i j) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : Separates J F u v) :
    ∃ b ∈ cone F, IsMinOn (fun x => P J (u + v - x)) (cone F) b ∧
      0 ≤ P J (u + v) - P J u - P J v ∧
      P J (u + v) - P J u - P J v ≤ P J (u + v) - P J (u + v - b) ∧
      P J (u + v) - P J (u + v - b) ≤ ∑ i, b i * mean J (u + v) i := by
  obtain ⟨b, ho, hP⟩ := exists_optimum hJ hu hv hs
  refine ⟨b, ho.feasible, ho.isMinOn, ?_, ?_, pressure_cost _ _ _⟩
  · rw [sub_sub]
    exact sub_nonneg.mpr (P_add_le hJ hu hv)
  rw [sub_sub]
  exact sub_le_sub_left hP _

/-- The infimum form of (8) on the original, unbounded cone. -/
theorem cross_pressure_sInf (hJ : ∀ i j, 0 ≤ J i j) (hu : 0 ≤ u) (hv : 0 ≤ v)
    (hs : Separates J F u v) :
    0 ≤ P J (u + v) - P J u - P J v ∧
      P J (u + v) - P J u - P J v ≤
        P J (u + v) - sInf ((fun x => P J (u + v - x)) '' cone F) := by
  obtain ⟨b, hb, hm, hlo, hhi, _⟩ := cross_pressure hJ hu hv hs
  have hleast : IsLeast ((fun x => P J (u + v - x)) '' cone F) (P J (u + v - b)) := by
    refine ⟨⟨b, hb, rfl⟩, ?_⟩
    rintro _ ⟨c, hc, rfl⟩
    exact hm hc
  rw [hleast.csInf_eq]
  exact ⟨hlo, hhi⟩

end IsingI.Barrier
