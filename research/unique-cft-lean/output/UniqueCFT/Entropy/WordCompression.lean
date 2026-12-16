module

public import UniqueCFT.Entropy.WordAncilla
public import UniqueCFT.Entropy.WordMutual
import Mathlib.Tactic.Linarith

/-! Adding an independent pure ancilla preserves mutual information.
A joint test compresses to a single matrix entry. The linear functional
is unchanged, while each quadratic penalty decreases. -/

@[expose] public section
noncomputable section
namespace UniqueCFT.Entropy.PulseWord.Algebra.Amplification

open scoped TensorProduct
open Set MeasureTheory Kosaki

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
    {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem put_norm (i : ι) (x : H) : ‖put i x‖ = ‖x‖ :=
  PiLp.norm_single (β := fun _ : ι => H) 2 i x

def putIso (i : ι) : H →ₗᵢ[ℂ] Space ι H := ⟨(put i).toLinearMap, put_norm i⟩

def putTensor (i : ι) : H ⊗[ℂ] H →ₗᵢ[ℂ] Space ι H ⊗[ℂ] Space ι H :=
  TensorProduct.mapIsometry (putIso i) (putIso i)

theorem putTensor_apply (i : ι) (x y : H) :
    putTensor (H := H) i (x ⊗ₜ[ℂ] y) = put i x ⊗ₜ[ℂ] put i y := rfl

variable [CompleteSpace H] [Nonempty ι] {A B : VonNeumannAlgebra H} {Ω : H} {t : ℝ}

def copy (ι : Type*) [Fintype ι] [DecidableEq ι] [Nonempty ι] (u : Trial A B) :
    Trial (lift ι A) (lift ι B) where
  n := u.n
  left k := diag ι (u.left k)
  right k := diag ι (u.right k)
  mem_left k := diag_mem ι (u.mem_left k)
  mem_right k := diag_mem ι (u.mem_right k)

theorem copy_objective (u : Trial A B) (i : ι) (Ω : H) (t : ℝ) :
    (copy ι u).objective (put i Ω) t = u.objective Ω t := by
  have hj : (copy ι u).joint (put i Ω) = put i (u.joint Ω) := by
    simp only [copy, Trial.joint, diag_put, map_sum]
    rfl
  have hr : (copy ι u).reference (put i Ω) = putTensor (H := H) i (u.reference Ω) := by
    simp only [copy, Trial.reference, ← diag_star, diag_put, map_sum, putTensor_apply]
    rfl
  rw [Trial.objective, hj, hr, put_norm, LinearIsometry.norm_map,
    inner_put_left, put_apply, ite_eq_left rfl]
  rfl

def compress (i : ι) (u : Trial (ampli ι A) (lift ι B)) : Trial A B where
  n := u.n
  left k := entry (u.left k) i i
  right k := entry (u.right k) i i
  mem_left k := entry_mem (u.mem_left k) i i
  mem_right k := entry_mem (le_join_left _ _ (u.mem_right k)) i i

theorem compress_joint (i : ι) (u : Trial (ampli ι A) (lift ι B)) (Ω : H) :
    (compress i u).joint Ω = u.joint (put i Ω) i := by
  unfold Trial.joint
  refine Eq.trans ?_ (map_sum (PiLp.proj 2 (𝕜 := ℂ) (fun _ : ι => H) i) _ _).symm
  apply Finset.sum_congr rfl
  intro k _
  obtain ⟨b, _, he⟩ := (mem_lift.mp (u.mem_right k))
  change (entry (u.left k) i i) (entry (u.right k) i i Ω) = u.left k (u.right k (put i Ω)) i
  rw [← he, entry_diag, diag_put]
  rfl

theorem compress_reference_inner (i : ι) (u : Trial (ampli ι A) (lift ι B))
    (Ω : H) (z : H ⊗[ℂ] H) :
    inner ℂ (u.reference (put i Ω)) (putTensor (H := H) i z) =
      inner ℂ ((compress i u).reference Ω) z := by
  induction z using TensorProduct.inductionOn with
  | add x y hx hy => rw [map_add, inner_add_right, hx, hy, inner_add_right]
  | tmul x y =>
    rw [putTensor_apply, Trial.reference, Trial.reference, sum_inner, sum_inner]
    apply Finset.sum_congr rfl
    intro k _
    simp only [TensorProduct.inner_tmul, inner_put_right, compress, ← entry_star, entry_apply]

theorem compress_reference_le (i : ι) (u : Trial (ampli ι A) (lift ι B)) (Ω : H) :
    ‖(compress i u).reference Ω‖ ≤ ‖u.reference (put i Ω)‖ := by
  let z := (compress i u).reference Ω
  have he := (Complex.re_le_norm _).trans
    (norm_inner_le_norm (u.reference (put i Ω)) (putTensor (H := H) i z))
  rw [compress_reference_inner, LinearIsometry.norm_map] at he
  have hs : (inner ℂ z z).re = ‖z‖ ^ 2 := inner_self_eq_norm_sq (𝕜 := ℂ) z
  change ‖z‖ ≤ _
  rw [show (compress i u).reference Ω = z from rfl, hs] at he
  nlinarith only [he, norm_nonneg z, norm_nonneg (u.reference (put i Ω))]

theorem compress_objective_le (i : ι) (u : Trial (ampli ι A) (lift ι B)) (Ω : H)
    (ht : 0 < t) :
    u.objective (put i Ω) t ≤ (compress i u).objective Ω t := by
  rw [Trial.objective, Trial.objective, compress_joint, inner_put_left]
  exact sub_le_sub le_rfl (add_le_add
    (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (PiLp.norm_apply_le _ i) 2) ht.le)
    (pow_le_pow_left₀ (norm_nonneg _) (compress_reference_le i u Ω) 2))

theorem resolvent_copy (i : ι) (hΩ : ‖Ω‖ = 1) (A B : VonNeumannAlgebra H) (ht : 0 < t) :
    resolvent (put i Ω) (lift ι A) (lift ι B) t = resolvent Ω A B t ∧
    resolvent (put i Ω) (ampli ι A) (lift ι B) t = resolvent Ω A B t := by
  have hp := (put_norm i Ω).trans hΩ
  have hl : resolvent Ω A B t ≤ resolvent (put i Ω) (lift ι A) (lift ι B) t :=
    ciSup_le fun u => (copy_objective u i Ω t).symm.le.trans ((copy ι u).le_resolvent hp ht)
  have hm := resolvent_mono hp (le_join_left (lift ι A) (ancilla ι H)) (le_refl (lift ι B)) ht
  have hu : resolvent (put i Ω) (ampli ι A) (lift ι B) t ≤ resolvent Ω A B t :=
    ciSup_le fun u => (compress_objective_le i u Ω ht).trans ((compress i u).le_resolvent hΩ ht)
  exact ⟨le_antisymm (hm.trans hu) hl, le_antisymm hu (hl.trans hm)⟩

theorem mutual_copy (i : ι) (hΩ : ‖Ω‖ = 1) (A B : VonNeumannAlgebra H) :
    mutualInfo (put i Ω) (lift ι A) (lift ι B) = mutualInfo Ω A B ∧
    mutualInfo (put i Ω) (ampli ι A) (lift ι B) = mutualInfo Ω A B := by
  constructor
  · apply setIntegral_congr_fun measurableSet_Ioi
    exact fun t ht => congrArg (fun x => x - 1/(1+t)) (resolvent_copy i hΩ A B ht).1
  · apply setIntegral_congr_fun measurableSet_Ioi
    exact fun t ht => congrArg (fun x => x - 1/(1+t)) (resolvent_copy i hΩ A B ht).2

end UniqueCFT.Entropy.PulseWord.Algebra.Amplification
end
