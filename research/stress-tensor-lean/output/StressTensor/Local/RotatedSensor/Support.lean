module

public import StressTensor.Local.Remote.Main
public import StressTensor.Local.Grid.Rigid.Pair

/-! Exterior probes in a rotated observation.  The original lattice is
unchanged.  The support fits within the old cube of radius L, hence
inside the rotated cube of radius 2L in the larger ambient grid. -/

@[expose] public section
noncomputable section
namespace StressTensor.Local.RotatedSensor

open Filter MeasureTheory QFTInfra.Foundation
open QFTModel.Ising3D QFTModel.Ising3D.QuantumFieldTheory
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open StressTensor.Affine (Space rawSignal strength)
open StressTensor.Affine.Rotated (domain mem_domain coord norm_mulVec transpose_orthogonal)
open scoped Topology RealInnerProductSpace

variable {M L K : ℕ} {δ : ℝ} {y : Point 2} {f : RealTest} {U : Tensor}

theorem enlarge (hδ : 0 < δ) (hLK : L ≤ K)
    (hf : tsupport (f : Point 2 → ℝ) ⊆ {v | δ*M < ‖v-y‖ ∧ ‖v-y‖ < δ*L}) :
    tsupport (f : Point 2 → ℝ) ⊆ {v | δ*M < ‖v-y‖ ∧ ‖v-y‖ < δ*K} :=
  fun _ hv => ⟨(hf hv).1,(hf hv).2.trans_le (mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hLK) hδ.le)⟩

theorem fits (hU : U.transpose * U = 1) {s : ℕ} (hs : 0 < s)
    (i : ↥(Grid.Box s (4*L))) (hi : i.val ∈ Grid.Box s L) :
    i.val ∈ domain U 0 s (4*L) (2*L) := by
  refine mem_domain.mpr ⟨i.property,?_⟩
  rw [coord,sub_zero,Nat.cast_mul,Nat.cast_ofNat]
  exact (norm_mulVec (transpose_orthogonal hU) _).trans
    (mul_le_mul_of_nonneg_left ((Grid.mem_box hs L _).mp hi) (by norm_num))

theorem weighted_reading (ν : CriticalState) (hU : U.transpose * U = 1)
    {s : ℕ} (hs : 0 < s) {q : Space (Grid.Box s (4*L))}
    (hq : ∀ i : ↥(Grid.Box s (4*L)), i.val ∉ Grid.Box s L → q i = 0)
    (σ : SpinConfiguration) :
    ⟪q, rawSignal (Grid.Box s (4*L)) (Grid.weight ν s (domain U 0 s (4*L) (2*L))) σ⟫ =
      ⟪q, rawSignal (Grid.Box s (4*L)) (strength ν s) σ⟫ := by
  rw [PiLp.inner_apply,PiLp.inner_apply]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : i.val ∈ Grid.Box s L
  · simp only [rawSignal, WithLp.ofLp_toLp,Grid.weight,ite_eq_left (fits hU hs i hi),strength]
  rw [hq i hi,inner_zero_left,inner_zero_left]

variable (ν : CriticalState) (z : ℝ → NormalizationFactor)
    {R : ℕ → ℝ} {s : ℕ → ℕ} {x : ℕ → Site}
    (hR : Tendsto R atTop atTop) (hs : Tendsto s atTop atTop)
    (hratio : Tendsto (fun n => (s n : ℝ) / R n) atTop (𝓝 δ)) (hδ : 0 < δ)
    (hx : Tendsto (fun n => latticePoint (R n)⁻¹ (x n)) atTop (𝓝 y))
    (hML : 2*M < L)
    (hf : tsupport (f : Point 2 → ℝ) ⊆ {v | δ*((2*M:ℕ):ℝ) < ‖v-y‖ ∧ ‖v-y‖ < δ*L})

include hR hs hratio hδ hx hML hf

theorem vanishes :
    ∀ᶠ n in atTop, ∀ i : ↥(Grid.Box (s n) (4*L)), i.val ∈ Grid.Box (s n) (2*M) →
      Remote.sensor ν z f (R n) (x n) (s n) (4*L) i = 0 :=
  Remote.sensor_vanishes ν z hR hs hratio hδ hx (M := 2*M) (by omega)
    (enlarge hδ (by omega) hf)

theorem outside :
    ∀ᶠ n in atTop, ∀ i : ↥(Grid.Box (s n) (4*L)), i.val ∉ Grid.Box (s n) L →
      Remote.sensor ν z f (R n) (x n) (s n) (4*L) i = 0 := by
  filter_upwards [Remote.eventually_annulus hR hs hratio hδ hx hML hf] with n hn i hi
  have hz : f (latticePoint (R n)⁻¹ (i.val + x n)) = 0 :=
    by_contra fun he => hi (hn _ he).2
  rw [Remote.sensor_apply,hz,mul_zero,zero_div]

omit hR hs hratio hδ hx hML hf in
theorem reads (hU : U.transpose * U = 1)
    (hR : Tendsto R atTop atTop) (hs : Tendsto s atTop atTop)
    (hratio : Tendsto (fun n => (s n : ℝ) / R n) atTop (𝓝 δ)) (hδ : 0 < δ)
    (hx : Tendsto (fun n => latticePoint (R n)⁻¹ (x n)) atTop (𝓝 y))
    (hML : 2*M < L)
    (hf : tsupport (f : Point 2 → ℝ) ⊆ {v | δ*((2*M:ℕ):ℝ) < ‖v-y‖ ∧ ‖v-y‖ < δ*L}) :
    ∀ᶠ n in atTop, ∀ σ : SpinConfiguration,
      ⟪Remote.sensor ν z f (R n) (x n) (s n) (4*L),
        rawSignal (Grid.Box (s n) (4*L))
          (Grid.weight ν (s n) (domain U 0 (s n) (4*L) (2*L))) σ⟫ =
        (z (R n)⁻¹ : ℝ) * rawMagnetization (R n)⁻¹ (fun i => σ (i - x n)) f := by
  filter_upwards [hs.eventually (eventually_gt_atTop 0),
    outside ν z hR hs hratio hδ hx hML hf,
    Remote.sensor_reads ν z hR hs hratio hδ hx (M := 2*M) (L := 4*L)
      (by omega) (enlarge hδ (by omega) hf)] with n hn hv hr σ
  exact (weighted_reading ν hU hn hv σ).trans (hr σ)

end StressTensor.Local.RotatedSensor
end
