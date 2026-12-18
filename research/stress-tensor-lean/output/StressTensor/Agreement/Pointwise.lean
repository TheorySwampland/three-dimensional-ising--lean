module

public import StressTensor.Agreement.Expansion
import NonzeroQFT.AngularVolume

/-! Testing a nearest-site kernel by a position-dependent matrix. The
nine scalar component limits are enough, with no regularity of the kernel
at coincidence points. -/

@[expose] public section
noncomputable section
namespace StressTensor.Agreement

open Filter MeasureTheory QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (ae_injective_config)
open scoped Topology

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}
    {K : MixedKernel} {m : ℕ} {H : Point 2 → Tensor} {f : Fin m → RealTest}

def integrand (K : MixedKernel) (H : Point 2 → Tensor) (f : Fin m → RealTest)
    (p : Position m) : ℝ :=
  K 1 m ![p.1] p.2 ![H p.1] * ∏ i, f i (p.2 i)

/-- At arity one in the stress slot the lattice moment is exactly linear
in all nine entries of the matrix. -/
theorem lattice_components (ν : CriticalState) (z : ℝ → NormalizationFactor) (ℓ : ℝ × ℝ)
    (a : ℝ) (u : Site) (q : Fin m → Site) (A : Tensor) :
    latticeMoment ν z ℓ a ![u] q ![A] =
      ∑ i, ∑ j, A i j * latticeMoment ν z ℓ a ![u] q ![Matrix.single i j 1] := by
  simp only [latticeMoment, Fin.prod_univ_one, Matrix.cons_val_zero, contract_single, one_mul]
  simp only [contract, Finset.sum_div, Finset.sum_mul]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      rw [← integral_const_mul]
      refine integral_congr_ae (Eventually.of_forall fun σ => ?_)
      ring
    · intro j _
      apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
      fun_prop
  · intro i _
    apply Continuous.integrable_of_hasCompactSupport _ (.of_compactSpace _)
    fun_prop

/-- Move the matrix coefficients with the nearest stress site. -/
theorem varying_tensor (hK : HasSeparatedLimit ν z ℓ K) (hH : IsTensorTest H)
    (p : Position m) (hp : IsSeparated ![p.1] p.2) :
    Tendsto (fun a => latticeMoment ν z ℓ a ![roundSite a p.1] (sample p.2 a)
      ![H (latticePoint a (roundSite a p.1))]) (𝓝[>] 0) (𝓝 (K 1 m ![p.1] p.2 ![H p.1])) := by
  have ht (A : Tensor) : Tendsto
      (fun a => latticeMoment ν z ℓ a ![roundSite a p.1] (sample p.2 a) ![A])
      (𝓝[>] 0) (𝓝 (K 1 m ![p.1] p.2 ![A])) := by
    refine hK 1 m ![p.1] p.2 hp ![A] (fun a => ![roundSite a p.1]) (sample p.2) ?_
    intro a ha
    refine ⟨?_, nearest _ ha⟩
    intro i d
    rw [Subsingleton.elim i 0]
    exact nearest ![p.1] ha 0 d
  have he : K 1 m ![p.1] p.2 ![H p.1] =
      ∑ i, ∑ j, H p.1 i j * K 1 m ![p.1] p.2 ![Matrix.single i j 1] := by
    refine tendsto_nhds_unique ((ht (H p.1)).congr fun a =>
      lattice_components ν z ℓ a (roundSite a p.1) (sample p.2 a) (H p.1)) ?_
    exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
      (ht (Matrix.single i j 1)).const_mul (H p.1 i j)
  rw [he]
  simp_rw [lattice_components ν z ℓ _ _ _ (H (latticePoint _ _))]
  exact tendsto_finsetSum _ fun i _ => tendsto_finsetSum _ fun j _ =>
    (((hH.2.2 i j).continuous.tendsto p.1).comp (locate_tendsto p).fst_nhds).mul
      (ht (Matrix.single i j 1))

theorem step_tendsto (hK : HasSeparatedLimit ν z ℓ K) (hH : IsTensorTest H)
    (f : Fin m → RealTest) (p : Position m) (hp : IsSeparated ![p.1] p.2) :
    Tendsto (fun a => step ν z ℓ H f a p) (𝓝[>] 0) (𝓝 (integrand K H f p)) := by
  refine (varying_tensor hK hH p hp).mul ?_
  exact tendsto_finsetProd _ fun i _ =>
    ((f i).continuous.tendsto _).comp (tendsto_pi_nhds.mp (locate_tendsto p).snd_nhds i)

theorem ae_separated (m : ℕ) :
    ∀ᵐ p : Position m ∂volume, IsSeparated ![p.1] p.2 := by
  have hm := (volume_preserving_piFinSuccAbove (n := m) (fun _ => Point 2) 0).symm
  filter_upwards [hm.quasiMeasurePreserving.ae (ae_injective_config (m+1))] with p hp
  simp only [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv, Fin.insertNth_zero,
    Equiv.coe_fn_mk, Fin.zero_succAbove, cast_eq] at hp
  rw [IsSeparated, Fin.append_left_eq_cons]
  exact hp.comp (Fin.cast_injective _)

theorem step_tendsto_ae (hK : HasSeparatedLimit ν z ℓ K) (hH : IsTensorTest H)
    (f : Fin m → RealTest) :
    ∀ᵐ p ∂volume, Tendsto (fun a => step ν z ℓ H f a p)
      (𝓝[>] 0) (𝓝 (integrand K H f p)) :=
  (ae_separated m).mono fun p hp => step_tendsto hK hH f p hp

end StressTensor.Agreement
end
