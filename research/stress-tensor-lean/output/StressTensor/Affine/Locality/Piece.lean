module

public import StressTensor.Affine.Locality.Cost
public import StressTensor.Affine.Partition.Support
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! A partition normalized at its own centers. Removing one power of
distance from the decay exponent absorbs the linear growth of the
velocity, independent of the size of the observation window. -/

@[expose] public section
noncomputable section
namespace StressTensor.Affine.Locality

open Filter MeasureTheory QFTModel.Ising3D UniqueCFT.Observation
open ConstructiveQFT.Model.Ising3D.ScalingLimit (latticeRadius)

variable {s : ℕ} {D : Finset Site} {z o : Site}
    {l H B K L N X P : ℝ} {u v : Velocity}

def growth (s : ℕ) (z o : Site) : ℝ := (latticeRadius (o-z):ℝ)/s + 1

theorem growth_pos (s : ℕ) (z o : Site) : 0 < growth s z o := by
  unfold growth
  positivity

def Moderate (z : Site) (s : ℕ) (B : ℝ) (v : Velocity) : Prop :=
  (∀ d, |v z d| ≤ B*s) ∧ ∀ i j d, |v i d-v j d| ≤ 3*B*latticeRadius (i-j)

/-- Decompositions for all observation sets in a physical window. -/
def PartitionAt (s : ℕ) (l H K : ℝ) : Prop :=
  ∀ (z : Site) (D : Finset Site) (L : ℝ), (s:ℝ) ≤ L →
  (∀ i ∈ D, (latticeRadius (i-z):ℝ) ≤ 32*L) →
  ∀ B : ℝ, 0 ≤ B → ∀ v : Velocity, Moderate z s B v →
    ∃ (J : Finset Site) (w : Site → Velocity), Partition.Packed J s K ∧
      (∀ x ∈ J, (latticeRadius (x-z):ℝ) ≤ 33*L) ∧
      (∀ i ∈ D, ∑ x ∈ J, growth s z x • w x i = v i) ∧
      (∀ x ∈ J, Small x s l (H*B) (w x)) ∧
      (∀ x ∈ J, ∀ i, v i = 0 → w x i = 0)

theorem partition_at (hl : 0 < l) (hl' : l ≤ 1) :
    ∃ H K : ℝ, 0 < H ∧ 0 < K ∧ ∀ᶠ s : ℕ in atTop, PartitionAt s l H K := by
  obtain ⟨H,K,hH,hK,h⟩ := Partition.centered_support l hl hl'
  refine ⟨H,K,hH,hK,?_⟩
  filter_upwards [h, eventually_gt_atTop (0:ℕ)] with s ht hs
  intro z D L hL hD B hB v hv
  have hs' : (0:ℝ) < s := Nat.cast_pos.mpr hs
  have he := div_mul_cancel₀ (32*L) hs'.ne'
  obtain ⟨J,w,_,hpack,hcenter,hsum,hsize,hlip,hzero,hvanish⟩ :=
    ht (32*L/s) ((le_div_iff₀ hs').mpr (by linarith)) z D
      (fun i hi => (hD i hi).trans_eq he.symm) B hB v hv.1 hv.2
  refine ⟨J, fun x => (growth s z x)⁻¹ • w x, hpack, ?_, ?_, ?_, ?_⟩
  · intro x hx
    refine (hcenter x hx).trans ?_
    rw [add_mul, he]
    linarith
  · intro i hi
    rw [← hsum i hi]
    exact Finset.sum_congr rfl fun x _ => smul_inv_smul₀ (growth_pos s z x).ne' (w x i)
  · intro x hx
    have hg := growth_pos s z x
    refine ⟨?_, ?_, ?_⟩
    · intro i d
      simp only [Pi.smul_apply, smul_eq_mul, abs_mul, abs_inv, abs_of_pos hg,
        inv_mul_le_iff₀ hg]
      refine (hsize x hx i d).trans_eq ?_
      rw [growth, ← mul_assoc _ (H*B), mul_comm _ (H*B), mul_assoc (H*B), add_mul,
        div_mul_cancel₀ _ hs'.ne', one_mul]
    · intro i j d
      simp only [Pi.smul_apply, smul_eq_mul, ← mul_sub, abs_mul, abs_inv, abs_of_pos hg,
        inv_mul_le_iff₀ hg]
      exact (hlip x hx i j d).trans_eq (by unfold growth; ring)
    intro i hi
    dsimp only
    rw [Pi.smul_apply, hzero x hx i hi, smul_zero]
  intro x hx i hi
  dsimp only
  rw [Pi.smul_apply, hvanish x hx i hi, smul_zero]

theorem absorb_growth (s : ℕ) (z o : Site) (hX : 0 ≤ X) (N : ℝ) :
    growth s z o * weight s z o X ^ (-(N+7)) ≤ weight s z o X ^ (-(N+6)) := by
  have hp := weight_pos s z o hX
  have he : growth s z o ≤ weight s z o X := by
    unfold weight growth
    linarith only [show 0 ≤ X / s by positivity]
  refine (mul_le_mul_of_nonneg_right he (Real.rpow_nonneg hp.le _)).trans_eq ?_
  rw [show -(N+6) = -(N+7)+1 by ring, Real.rpow_add_one hp.ne', mul_comm]

def total (K P : ℝ) := P * (K * Partition.sumConstant)

variable {Ω : Type*} [MeasurableSpace Ω] {μ : Measure Ω}

theorem collect (hs : 0 < s) (hK : 0 ≤ K) (hP : 0 ≤ P) (hX : 0 ≤ X) (hN : 0 ≤ N)
    (h : PartitionAt s l H K) (hL : (s:ℝ) ≤ L)
    (hD : ∀ i ∈ D, (latticeRadius (i-z):ℝ) ≤ 32*L)
    (hB : 0 ≤ B) (hv : Moderate z s B v) (F : Velocity →ₗ[ℝ] (Ω → ℝ))
    (hF : ∀ w : Velocity, (∀ i ∈ D, w i = v i) → F w = F v)
    (hc : ∀ (o : Site), (latticeRadius (o-z):ℝ) ≤ 33*L →
      ∀ u : Velocity, Small o s l (H*B) u → (∀ i, v i = 0 → u i = 0) →
      L2Bound μ (F u) (P * weight s z o X ^ (-(N+7)))) :
    L2Bound μ (F v) (total K P * (1 + X / s)^(-N)) := by
  obtain ⟨J,w,hpack,hcenter,hsum,hsmall,hzero⟩ := h z D L hL hD B hB v hv
  have ht (x : Site) (hx : x ∈ J) :
      L2Bound μ (F (growth s z x • w x)) (P * weight s z x X ^ (-(N+6))) := by
    have hb := (hc x (hcenter x hx) _ (hsmall x hx) (hzero x hx)).const_mul (growth s z x)
    rw [abs_of_pos (growth_pos s z x), mul_left_comm] at hb
    rw [map_smul]
    exact hb.mono (mul_le_mul_of_nonneg_left (absorb_growth s z x hX N) hP)
  have he := hF (∑ x ∈ J, growth s z x • w x) (by
    intro i hi
    rw [Finset.sum_apply]
    exact hsum i hi)
  rw [← he, map_sum]
  have hr := L2Bound.sum J (X := fun x => F (growth s z x • w x))
    (e := fun x => P * weight s z x X ^ (-(N+6))) ht
  rw [← Finset.mul_sum] at hr
  have hsum' := hpack.sum hs hK z (show 0 ≤ X/s by positivity) hN
  rw [total, mul_assoc]
  exact (hr.mono (mul_le_mul_of_nonneg_left hsum' hP)).congr
    (.of_forall fun i => (Finset.sum_apply i J _).symm)

end StressTensor.Affine.Locality
end
