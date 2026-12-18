module

public import StressTensor.Pointwise.Ray
public import NonzeroQFT.HankelLaplace
public import NonzeroQFT.HankelSpectrum

/-! Delayed Hankel forms for finite linear combinations of arbitrary
positive words. The half-delay on both sides makes positivity immediate.
Reciprocal-mesh interpolation is supplied by the Ising I spectral library. -/

@[expose] public section
noncomputable section
namespace StressTensor.Pointwise

open Filter Set QFTInfra.Foundation QFTModel.Ising3D
open QFTModel.Ising3D.QuantumFieldTheory.StressEnergyTensor
open ConstructiveQFT.Model.Ising3D.ScalingLimit (HankelPositive)
open scoped Topology

variable {K : MixedKernel} {n : ℕ}

theorem positive_finite (h : IsJointlyReflectionPositive K)
    {ι : Type} [Fintype ι] (w : ι → PositiveWord) (c : ι → ℝ) :
    0 ≤ ∑ i, ∑ j, c i * c j * reflectedPairing K (w i) (w j) := by
  let e := (Fintype.equivFin ι).symm
  refine (h _ (w ∘ e) (c ∘ e)).trans_eq ?_
  rw [← e.sum_comp (fun i => ∑ j, c i * c j * reflectedPairing K (w i) (w j))]
  exact Finset.sum_congr rfl fun i _ =>
    e.sum_comp (fun j => c (e i) * c j * reflectedPairing K (w (e i)) (w j))

/-- Quadratic reading of a finite family of words after adding a gap. -/
def packet (K : MixedKernel) (w : Fin n → PositiveWord) (c : Fin n → ℝ) (t : ℝ) :=
  ∑ i, ∑ j, c i * c j * ray K (w i) (w j) t

theorem packet_hankel (hp : IsJointlyReflectionPositive K) (he : Rigid K)
    (w : Fin n → PositiveWord) (c : Fin n → ℝ) (k : ℕ) :
    HankelPositive (fun m : ℕ => packet K w c (m / (k : ℝ))) := by
  intro ι _ d b l
  let s (i : ι) := (l / 2 + (d i : ℝ)) / (k : ℝ)
  have hs (i : ι) : 0 ≤ s i := by unfold s; positivity
  have h := positive_finite hp (fun i : ι × Fin n => shift (w i.2) (s i.1) (hs i.1))
    (fun i => b i.1 * c i.2)
  refine h.trans_eq ?_
  simp only [packet, Fintype.sum_prod_type, pair_shift he, Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun a _ =>
    Finset.sum_congr rfl fun b' _ => ?_
  have ht : s i + s j = ((↑(l + d i + d j) : ℝ) / k) := by
    unfold s
    push_cast
    ring
  rw [ht]
  ring

theorem packet_continuous (hc : Primary.Regular K)
    (w : Fin n → PositiveWord) (c : Fin n → ℝ) : ContinuousOn (packet K w c) (Ici 0) := by
  exact continuousOn_finsetSum _ fun i _ => continuousOn_finsetSum _ fun j _ =>
    continuousOn_const.mul (ray_continuous hc (w i) (w j))

/-- Translate all centres of a word away from the mirror. This contraction
is proved on the microscopic spins before the mesh is removed. -/
def Contractive (K : MixedKernel) : Prop :=
  ∀ (w : PositiveWord) (t : ℝ) (ht : 0 ≤ t),
    reflectedPairing K (shift w t ht) (shift w t ht) ≤ reflectedPairing K w w

variable {ν : CriticalState} {z : ℝ → NormalizationFactor} {ℓ : ℝ × ℝ}

theorem ray_bound (hm : HasSeparatedLimit ν z ℓ K) (hs : Contractive K)
    (u v : PositiveWord) {t : ℝ} (ht : 0 ≤ t) :
    |ray K u v t| ≤ reflectedPairing K u u + reflectedPairing K v v := by
  have hu := reflected_pairing_nonneg (jointly_reflection_positive hm) u
  have hv := reflected_pairing_nonneg (jointly_reflection_positive hm) v
  rw [ray_shift K u v ht]
  have hq := (reflected_pairing_sq_le hm u (shift v t ht)).trans
    (mul_le_mul_of_nonneg_left (hs v t ht) hu)
  refine (sq_le_sq₀ (abs_nonneg _) (add_nonneg hu hv)).mp ?_
  rw [sq_abs]
  exact hq.trans (by nlinarith [mul_nonneg hu hv])

theorem packet_bounded (hm : HasSeparatedLimit ν z ℓ K) (hs : Contractive K)
    (w : Fin n → PositiveWord) (c : Fin n → ℝ) :
    ∃ B : ℝ, ∀ t : ℝ, 0 ≤ t → |packet K w c t| ≤ B := by
  refine ⟨∑ i, ∑ j, |c i * c j| * (reflectedPairing K (w i) (w i) +
    reflectedPairing K (w j) (w j)), fun t ht => ?_⟩
  unfold packet
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ =>
    (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun j _ => ?_))
  rw [abs_mul]
  exact mul_le_mul_of_nonneg_left (ray_bound hm hs _ _ ht) (abs_nonneg _)

theorem packet_extension (hm : HasSeparatedLimit ν z ℓ K) (hs : Contractive K)
    (he : Rigid K) (hc : Primary.Regular K)
    (w : Fin n → PositiveWord) (c : Fin n → ℝ) :
    ∃ G : ℂ → ℂ, DifferentiableOn ℂ G {z | 0 < z.re} ∧
      (∀ t : ℝ, 0 < t → G t = (packet K w c t : ℂ)) ∧
      ∀ z, 0 < z.re → ‖G z‖ ≤ packet K w c 0 := by
  obtain ⟨B, hB⟩ := packet_bounded hm hs w c
  have hgrid (k : ℕ) := (packet_hankel (jointly_reflection_positive hm) he w c k).exists_hausdorff_measure
    ⟨B, fun n => hB _ (by positivity)⟩
  obtain ⟨_, G, _, hG, htr, hb⟩ := NonzeroQFT.exists_laplaceExtension_of_meshMoments
    (packet_continuous hc w c) (fun k _ => hgrid k)
  exact ⟨G, hG, fun t ht => htr t ht.le, fun ξ hξ => (hb ξ hξ).1.trans (hb ξ hξ).2⟩

end StressTensor.Pointwise
end
