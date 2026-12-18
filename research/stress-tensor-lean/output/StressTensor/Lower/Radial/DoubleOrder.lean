module

public import StressTensor.Lower.Radial.Double
public import StressTensor.Bump.Uniform.Trace

/-! A curried limit of continuous linear test readings has finite order.
The open set on which the limit is residually bounded may omit the origin.
Small translations of this set give a bound for differences. -/

@[expose] public section
noncomputable section
namespace StressTensor.Lower.Radial

open Filter QFTInfra.Foundation
open StressTensor.Bump.Uniform
  (carrier baire read read_test perturb perturb_entry tendsto_perturb
    Reading Window LinearOn FiniteOrder Estimate Jets)
open scoped Topology

variable {K : Set (Point 2)} {tf : Bool} {H : Window}

private theorem perturb_val (hK : IsCompact K) (u : ↥(carrier K tf))
    (h : Bump.Uniform.Test K tf H) (a : ℝ) :
    (perturb hK u h a).val = a • h.pack.val + u.val := by
  funext i j
  exact sub_eq_iff_eq_add.mp (perturb_entry hK u h a i j)

private theorem perturb_continuous (hK : IsCompact K) (h : Bump.Uniform.Test K tf H) (a : ℝ) :
    Continuous (fun u : ↥(carrier K tf) => perturb hK u h a) := by
  apply continuous_induced_rng.mpr
  simp only [Function.comp_def,perturb_val]
  exact continuous_const.add continuous_subtypeVal

private def translate (hK : IsCompact K) (h : Bump.Uniform.Test K tf H) (a : ℝ) :
    ↥(carrier K tf) ≃ₜ ↥(carrier K tf) where
  toFun u := perturb hK u h a
  invFun u := perturb hK u h (-a)
  left_inv u := by
    apply Subtype.ext
    rw [perturb_val,perturb_val,neg_smul,neg_add_cancel_left]
  right_inv u := by
    apply Subtype.ext
    rw [perturb_val,perturb_val,neg_smul,add_neg_cancel_left]
  continuous_toFun := perturb_continuous hK h a
  continuous_invFun := perturb_continuous hK h (-a)

private theorem finite_of_residual {L : Reading} (hK : IsCompact K) (hl : LinearOn L K tf)
    {B : ℝ} (hB : 0 ≤ B) {U : Set ↥(carrier K tf)} (hu : IsOpen U) (hn : U.Nonempty)
    (hb : ∀ᵇ u, u ∈ U → |L (read u.val)| ≤ B) :
    FiniteOrder L K tf := by
  have : BaireSpace ↥(carrier K tf) := baire K tf
  let M := 2*B + 1
  have hM : 0 < M := by unfold M; positivity
  by_contra hbad
  have fail (n : ℕ) : ∃ H, Bump.Uniform.Test K tf H ∧
      ∃ b : ℝ, 0 ≤ b ∧ Jets H n b ∧ M * ((n : ℝ) + 1) * b < |L H| := by
    by_contra! h
    exact hbad ⟨n,M * ((n : ℝ) + 1),by positivity,h⟩
  choose H hH b hpos hjet hlarge using fail
  have hV (n) : 0 < |L (H n)| :=
    lt_of_le_of_lt (mul_nonneg (by positivity) (hpos n)) (hlarge n)
  let a := fun n => M / |L (H n)|
  have ha (n) : 0 ≤ a n := (div_pos hM (hV n)).le
  have hs (n) : a n * b n ≤ 1 / ((n : ℝ) + 1) := by
    unfold a
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (hV n) (by positivity),one_mul,mul_right_comm]
    exact (hlarge n).le
  obtain ⟨u,hu',n,hv⟩ := residual_translation hu hn hb (fun n => translate hK (hH n) (a n))
    (fun u => tendsto_perturb hK u hH ha hjet hs)
  change |L (fun x => read u.val x - (-(a n)) • H n x)| ≤ B at hv
  rw [hl _ _ (read_test hK u) (hH n),neg_mul,sub_neg_eq_add] at hv
  have hh : M ≤ B+B := by
    calc
      M = |a n * L (H n)| := by
        rw [abs_mul,abs_of_nonneg (ha n)]
        exact (div_mul_cancel₀ _ (hV n).ne').symm
      _ = |L (read u.val) + a n * L (H n) - L (read u.val)| := by rw [add_sub_cancel_left]
      _ ≤ B+B := (abs_sub _ _).trans (add_le_add hv hu')
  unfold M at hh
  linarith only [hh]

/-- Finite order for the genuine double limit, even when the inner
sequence fails to converge for every fixed outer index. -/
theorem double_order {F : ℕ × ℕ → Reading} {L : Reading} (hK : IsCompact K)
    (h : ∀ i, LinearOn (F i) K tf ∧ FiniteOrder (F i) K tf)
    (ht : ∀ H, Bump.Uniform.Test K tf H → Tendsto (fun i => F i H) double (𝓝 (L H))) :
    LinearOn L K tf ∧ FiniteOrder L K tf := by
  have : BaireSpace ↥(carrier K tf) := baire K tf
  have : Nonempty ↥(carrier K tf) := ⟨(Bump.Uniform.Test.zero K tf).pack⟩
  have : double.NeBot := curry_neBot _ _
  have hl := Bump.Uniform.linear_limit (fun i => (h i).1) ht
  obtain ⟨B,U,hB,hu,hn,hb⟩ := residual_bound (fun i u => F i (read u.val))
    (fun u : ↥(carrier K tf) => L (read u.val))
    (fun i => Bump.Uniform.continuous_reading hK (h i).1 (h i).2)
    (fun u => ht _ (read_test hK u))
  exact ⟨hl,finite_of_residual hK hl hB hu hn hb⟩

theorem double_local {F : ℕ × ℕ → Reading} {L : Reading} (hK : IsCompact K)
    (h : ∀ i, ∃ N, Local (F i) K N)
    (ht : ∀ H, Test K H → Tendsto (fun i => F i H) double (𝓝 (L H))) :
    ∃ N, Local L K N :=
  Bump.Uniform.trace_iff.mpr (double_order (F := F) hK
    (fun i => Bump.Uniform.trace_iff.mp (h i))
    (fun H hH => ht H (Bump.Uniform.trace_test_iff.mp hH)))

end StressTensor.Lower.Radial
end
