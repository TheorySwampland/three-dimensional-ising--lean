module

public import StressTensor.Pointwise.Flatten
public import StressTensor.Pointwise.Chart
import NonzeroQFT.AngularDensityUniqueness

/-! Analyticity in a full chart of labelled cut increments. -/

@[expose] public section
noncomputable section
namespace StressTensor.Pointwise

open Filter Set Metric QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (configurationSuffixShift isOpen_setOf_injective_config
  exists_strict_rank_cut DistinctAxisProjections)
open scoped Topology

variable {n k m : ℕ} {K : MixedKernel} {ν : CriticalState}
    {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}

theorem time_cut (hm : MovingLimit ν z ℓ K) (he : Rigid K) (hc : Primary.Regular K)
    (A : Fin k → Tensor) {x : Config 2 (k+m)} (hx : Function.Injective x)
    {S : Set (Fin (k+m))} {a : ℝ} (hg : Gap S x a a) :
    ∃ δ > (0 : ℝ), ∃ B ≥ (0 : ℝ), ∀ᶠ y in 𝓝 x, ∃ G : ℂ → ℂ,
      DifferentiableOn ℂ G (ball 0 δ) ∧ (∀ ξ ∈ ball 0 δ, ‖G ξ‖ ≤ B) ∧
      ∀ t : ℝ, |t| < δ → G t = (entry K m A (move S y t) : ℂ) := by
  have h₁ : Gap {i | Fin.castAdd m i ∈ S} (unpack x : Config 2 k × Config 2 m).1 a a :=
    ⟨fun i => hg.1 (Fin.castAdd m i), fun i => hg.2 (Fin.castAdd m i)⟩
  have h₂ : Gap {i | Fin.natAdd k i ∈ S} (unpack x : Config 2 k × Config 2 m).2 a a :=
    ⟨fun i => hg.1 (Fin.natAdd k i), fun i => hg.2 (Fin.natAdd k i)⟩
  obtain ⟨δ, hδ, B, hB, h⟩ := local_time hm he hc A (unpack_separated hx) h₁ h₂
  refine ⟨δ, hδ, B, hB, ?_⟩
  filter_upwards [(continuous_unpack (k := k) (m := m)).tendsto x |>.eventually h]
    with y hy
  obtain ⟨G,hG,hM,hreal⟩ := hy
  exact ⟨G, hG, hM, fun t ht => hreal t ht⟩

/-- A local displacement preserves the separation of all labels, even
when the labels on a side belong to both species. -/
theorem suffix_injective {x : Config 2 n} (hx : Function.Injective x)
    (rank : Equiv.Perm (Fin n)) (d : Fin 3) (j : Fin n) :
    ∃ ε > (0 : ℝ), ∀ᶠ y in 𝓝 x, ∀ t : ℝ, |t| < ε →
      Function.Injective (configurationSuffixShift rank d j.val t y) := by
  let f : Config 2 n × ℝ → Config 2 n := fun p => configurationSuffixShift rank d j.val p.2 p.1
  have hf : Continuous f := by
    refine continuous_pi fun i => continuous_pi fun r => ?_
    simp only [f, configurationSuffixShift]
    split_ifs <;> fun_prop
  have h0 : f (x,0) = x := by funext i r; simp [f, configurationSuffixShift]
  have ht := (isOpen_setOf_injective_config 2 n).preimage hf
  have hp : (x,0) ∈ f ⁻¹' {p | Function.Injective p} := by
    rw [mem_preimage, h0]
    exact hx
  obtain ⟨U,hU,V,hV,h⟩ := mem_nhds_prod_iff.mp (ht.mem_nhds hp)
  obtain ⟨ε,hε,hball⟩ := Metric.mem_nhds_iff.mp hV
  exact ⟨ε, hε, (eventually_mem_set.mpr hU).mono fun y hy t ht =>
    h (show (y,t) ∈ U ×ˢ V from ⟨hy, hball (by simpa [mem_ball, Real.dist_eq] using ht)⟩)⟩

theorem entry_cut (hm : MovingLimit ν z ℓ K) (he : Rigid K) (hc : Primary.Regular K)
    (A : Fin k → Tensor) {x : Config 2 (k+m)} (hx : Function.Injective x)
    (rank : Fin 3 → Equiv.Perm (Fin (k+m)))
    (hr : ∀ d, StrictMono (fun i => x ((rank d).symm i) d)) (p : Fin 3 × Fin (k+m)) :
    CutSection (entry K m A) x p rank := by
  obtain ⟨d,j⟩ := p
  obtain ⟨a, hL, hR⟩ := exists_strict_rank_cut (fun i => x i d) (rank d) (hr d) j
  let S := {i | j ≤ rank d i}
  have hg : Gap S (acted (turn d) x) a a := by
    constructor
    · intro i hi
      rw [turned_time]
      exact hL i hi
    · intro i hi
      rw [turned_time]
      exact hR i hi
  have hQ := turn_orthogonal d
  obtain ⟨δ,hδ,B,hB,hnear⟩ := time_cut hm he hc (fun i => transform (turn d) (A i))
    (acted_injective hQ hx) hg
  obtain ⟨ε,hε,hsep⟩ := suffix_injective hx (rank d) d j
  refine ⟨min δ ε, lt_min hδ hε, B, hB, ?_⟩
  filter_upwards [hsep, ((acted_continuous (turn d)).tendsto x).eventually hnear] with y hy hh
  obtain ⟨G,hG,hbound,hreal⟩ := hh
  refine ⟨G, hG.mono (ball_subset_ball (min_le_left _ _)),
    fun ξ hξ => hbound ξ (ball_subset_ball (min_le_left _ _) hξ), fun t ht => ?_⟩
  rw [hreal t (ht.trans_le (min_le_left _ _)),
    ← entry_acted he A (hy t (ht.trans_le (min_le_right _ _))) hQ, turn_shift]

theorem analytic_ordered (hm : MovingLimit ν z ℓ K) (he : Rigid K) (hc : Primary.Regular K)
    (A : Fin k → Tensor) {x : Config 2 (k+m)} (hx : DistinctAxisProjections x) :
    AnalyticAt ℝ (entry K m A) x := by
  obtain ⟨rank,hr⟩ := hx.exists_rank
  refine analytic_of_cut rank ?_ (entry_cut hm he hc A hx.injective rank hr)
  filter_upwards [(isOpen_setOf_injective_config 2 (k+m)).mem_nhds hx.injective] with y hy
  exact entry_continuous hc A hy

end StressTensor.Pointwise
end
