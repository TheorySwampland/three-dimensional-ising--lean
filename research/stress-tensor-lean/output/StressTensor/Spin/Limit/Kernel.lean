module

public import StressTensor.Spin.Limit.Uniform
public import StressTensor.Sampling
import UniqueCFT.Limit.Unit
import NonzeroQFT.AngularDensityUniqueness

/-! Identification of the zero-stress slice of a mixed kernel.
Only its values on distinct configurations are prescribed. -/

@[expose] public section
noncomputable section
namespace StressTensor.Spin

open Filter MeasureTheory QFTInfra.Foundation UniqueCFT
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (isOpen_setOf_injective_config)
open scoped Topology

variable {ν : CriticalState} {μ : FieldLaw} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : CorrelationKernel} {L : MixedKernel} {m : ℕ} {x : Config 2 m}

/-- Arbitrary redefinitions on diagonals leave the off-diagonal
Schwinger distributions unchanged, including their regularity. -/
theorem represents_congr {J : CorrelationKernel} (hK : RepresentsSeparatedMoments μ K)
    (he : ∀ n (x : Config 2 n), Function.Injective x → J n x = K n x) :
    RepresentsSeparatedMoments μ J := by
  obtain ⟨M, hM, hreg⟩ := hK
  refine ⟨M, hM, fun n => ⟨(hreg n).1.congr (he n), ?_⟩⟩
  intro f hf hd
  have hfg : (fun x => (J n x : ℂ) * f x) = fun x => (K n x : ℂ) * f x := by
    funext y
    by_cases hy : f y = 0
    · simp only [hy, mul_zero]
    have hi : Function.Injective y := fun i j hij => by
      by_contra hn
      exact Set.disjoint_left.mp hd (subset_tsupport _ hy) ⟨i, j, hn, hij⟩
    rw [he n y hi]
  dsimp only
  rw [hfg]
  exact (hreg n).2 f hf hd

/-- A fixed magnetic witness works on the whole positive mesh. -/
theorem StableAt.moving (h : StableAt ν z x)
    (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z μ) (hn : IsNonzeroLaw μ)
    (hK : RepresentsSeparatedMoments μ K) (hx : Function.Injective x)
    (q : ℝ → Fin m → Site)
    (hq : ∀ i, Tendsto (fun a => latticePoint a (q a i)) (𝓝[>] 0) (𝓝 (x i))) :
    Tendsto (fun a => latticeMoment ν z ℓ a Fin.elim0 (q a) Fin.elim0)
      (𝓝[>] 0) (𝓝 (K m x)) := by
  apply tendsto_of_vanishing_mesh
  intro a ha
  have ht : Tendsto a atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.mpr ⟨ha.2, Eventually.of_forall ha.1⟩
  exact h.limit hl hn hK hx ha (u := q ∘ a) (fun i => (hq i).comp ht) ℓ

/-- No smoothness of the candidate mixed kernel is needed to identify its
pure magnetic slice at every separated tuple. -/
theorem StableAt.eq_magnetic (h : StableAt ν z x)
    (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z μ) (hn : IsNonzeroLaw μ)
    (hK : RepresentsSeparatedMoments μ K) (hx : Function.Injective x)
    (hs : HasSeparatedLimit ν z ℓ L) : magneticKernel L m x = K m x := by
  have he : IsSeparated (Fin.elim0 : Config 2 0) x :=
    separated_iff.mpr ⟨Function.injective_of_subsingleton _, hx, fun i => Fin.elim0 i⟩
  exact tendsto_nhds_unique (hs 0 m _ _ he Fin.elim0 (fun _ => Fin.elim0) (sample x)
    (fun _ ha => ⟨fun i => Fin.elim0 i, nearest x ha⟩))
    (h.moving hl hn hK hx _ (sample_tendsto (fun _ ha => nearest x ha)))

/-- Uniform on every separated compact set, with no measurability condition
on the tie selection. -/
theorem uniformly_of_stable (hl : IsWeakFieldLimit ν (𝓝[>] 0) id z μ) (hn : IsNonzeroLaw μ)
    (hK : RepresentsSeparatedMoments μ K) (h : ∀ x : Config 2 m, Function.Injective x → StableAt ν z x)
    (ℓ : ℝ × ℝ) (q : ℝ → Config 2 m → Fin m → Site)
    (hq : ∀ a, 0 < a → ∀ x, IsNearest a x (q a x)) :
    TendstoLocallyUniformlyOn (fun a x => latticeMoment ν z ℓ a Fin.elim0 (q a x) Fin.elim0)
      (K m) (𝓝[>] 0) {x | Function.Injective x} := by
  rw [tendstoLocallyUniformlyOn_iff_forall_isCompact (isOpen_setOf_injective_config 2 m)]
  intro S hs hS
  rw [Metric.tendstoUniformlyOn_iff]
  intro ε hε
  obtain ⟨δ, hδ, hu⟩ := uniform_of_stable hl hn hK hS (fun _ hx => hs hx)
    (fun x hx => h x (hs hx)) ℓ hε
  have ht : Tendsto id (𝓝[>] (0 : ℝ)) (𝓝 0) :=
    tendsto_nhdsWithin_of_tendsto_nhds tendsto_id
  filter_upwards [self_mem_nhdsWithin, ht.eventually_lt_const hδ] with a ha had x hx
  have ha' : 0 < a := ha
  rw [dist_comm, Real.dist_eq]
  exact hu a ha' had x hx _ ((nearest_error ha' (hq a ha' x)).trans_lt
    ((half_lt_self ha').trans had))

end StressTensor.Spin
end
